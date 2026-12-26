module

public import Waterdrop.Analysis.LinearPencilDecay
public import Waterdrop.Analysis.QuadraticTails
public import Waterdrop.Pencil.FiniteAxis

/-! The spatial degree tests really give the quadratic tail estimate in
Appendix C, jointly for the value and the ordinary first input derivative. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Complex Set Filter Bornology ResidueWeights
open scoped Polynomial

private theorem gap_of_natDegree {F H : ℂ[X]} (e : ℕ) (nz : F≠0) (h : H.natDegree+2 ≤ (e+1)*F.natDegree) :
    (X^2*H).degree ≤ (F^(e+1)).degree := by
  rw [degree_eq_natDegree (pow_ne_zero _ nz),natDegree_pow]
  apply natDegree_le_iff_degree_le.mp
  exact natDegree_mul_le.trans (by simpa [Nat.add_comm] using h)

/-- At every sufficiently large complex spatial point one bound works for
the entire input interval. Both tail terms use the degree of the original
monic numerator, including corrected rows. -/
theorem axisRemainder_decay {n s L b qStar : ℕ} (hn : 0<n) (hs : 0<s) (hb : L+1≤b)
    (cap : qStar+2 ≤ n+(b+1)*s) (η : ℝ) {γ : ℝ} (hg : γ≠0) (τ c : ℝ)
    (R : ℂ[X]) (rn : R ≠ 0) (deg : R.natDegree = numeratorDegree n L qStar) :
    ∃ C > (0:ℝ), ∀ᶠ w : ℂ in cobounded ℂ, ∀ t : ℝ, |t|≤1 →
      let f := fun v : ℝ => axisRemainder n s L b η γ τ c R v w
      DifferentiableAt ℝ f t ∧ ‖w‖^2*‖f t‖ ≤ C ∧ ‖w‖^2*‖deriv f t‖ ≤ C := by
  let A := nodePolynomial n τ
  let F := fixedPoly n s η γ τ
  let B := lift (fixedDivisor n L τ)
  let H := tailNumerator n L b τ R
  let W := A*F.derivative-A.derivative*F
  have a0 : A≠0 := nodal_monic.ne_zero
  have b0 : B≠0 := (((nodal_monic.pow L).mul nodal_monic).map _).ne_zero
  have da : A.natDegree = n := by simp [A,nodePolynomial,natDegree_nodal]
  have df : F.natDegree = n+s := (pencil_degree n hs _ _ (ofReal_ne_zero.mpr hg) (τ:ℂ) 0).1
  have f0 : F≠0 := by intro eq; rw [eq,natDegree_zero] at df; omega
  have smaller : A.degree < F.degree := by
    rw [degree_eq_natDegree a0,degree_eq_natDegree f0,da,df]
    exact WithBot.coe_lt_coe.mpr (by omega : n<n+s)
  have db : B.natDegree = L*n + (markedNodes n).card := by
    rw [show B = _ from fixedDivisor_eq n L τ,natDegree_mul (pow_ne_zero _ a0) nodal_monic.ne_zero,
      natDegree_pow,da,natDegree_nodal]
  have clear : B*H=R*A^b := tailNumerator_clear n hb τ R
  have h0 : H≠0 := fun z => mul_ne_zero rn (pow_ne_zero b a0) (clear.symm.trans (by rw [z,mul_zero]))
  have exactH := congrArg natDegree clear
  rw [natDegree_mul b0 h0,natDegree_mul rn (pow_ne_zero _ a0),natDegree_pow,da,db,deg,
    numeratorDegree,← markedNodes_card] at exactH
  have gap₁ : H.natDegree+2 ≤ (b+1)*F.natDegree := by rw [df]; nlinarith only [exactH,cap]
  have gap₂ : W.natDegree+2 ≤ (1+1)*F.natDegree := by
    have upper := natDegree_sub_le (A*F.derivative) (A.derivative*F)
    change W.natDegree ≤ _ at upper
    have m₁ := natDegree_mul_le (p := A) (q := F.derivative)
    have m₂ := natDegree_mul_le (p := A.derivative) (q := F)
    have d₁ := natDegree_derivative_le A
    have d₂ := natDegree_derivative_le F
    rw [df] at *
    omega
  let g : ℂ[X] := X^b
  let l : ℂ[X] := C (I*(c:ℂ))*X^(L-1)*X
  obtain ⟨C₁,c₁,upper₁⟩ := LinearPencilDecay.uniform_decay F A H g b smaller (gap_of_natDegree b f0 gap₁)
  obtain ⟨C₂,c₂,upper₂⟩ := LinearPencilDecay.uniform_decay F A W l 1 smaller (gap_of_natDegree 1 f0 gap₂)
  have split (v : ℝ) (w : ℂ) : axisRemainder n s L b η γ τ c R v w =
      LinearPencilDecay.term F A H g b v w + LinearPencilDecay.term F A W l 1 v w := by
    simp only [axisRemainder,LinearPencilDecay.term,F,A,H,W,g,l,pencilAt_eq_linear,eval_sub,eval_mul,eval_C,
      eval_pow,eval_X,ofReal_mul,ofReal_pow,pow_one]
    ring
  refine ⟨C₁+C₂,add_pos c₁ c₂,?_⟩
  filter_upwards [upper₁,upper₂] with w both₁ both₂
  intro t ht
  obtain ⟨d₁,v₁,s₁⟩ := both₁ t ht
  obtain ⟨d₂,v₂,s₂⟩ := both₂ t ht
  have estimate {a b : ℂ} (h₁ : ‖w‖^2*‖a‖ ≤ C₁) (h₂ : ‖w‖^2*‖b‖ ≤ C₂) :
      ‖w‖^2*‖a+b‖ ≤ C₁+C₂ := by
    calc
      _ ≤ ‖w‖^2*(‖a‖+‖b‖) := mul_le_mul_of_nonneg_left (norm_add_le ..) (sq_nonneg _)
      _ ≤ _ := by rw [mul_add]; exact add_le_add h₁ h₂
  dsimp only
  simp_rw [split]
  exact ⟨d₁.add d₂,estimate v₁ v₂,by rw [deriv_fun_add d₁ d₂]; exact estimate s₁ s₂⟩

/-- The omitted complex integrals on both half-axes and the derivative of
their sum are simultaneously small for one integer cutoff. -/
theorem axisRemainder_cutoff {n s L b qStar : ℕ} (hn : 0<n) (hs : 0<s) (hb : L+1≤b)
    (cap : qStar+2 ≤ n+(b+1)*s) (η : ℝ) {γ : ℝ} (hg : γ≠0) (τ c : ℝ)
    (R : ℂ[X]) (rn : R ≠ 0) (deg : R.natDegree = numeratorDegree n L qStar)
    {ε : ℝ} (hε : 0<ε) :
    ∃ M : ℕ, 0<M ∧ QuadraticTails.smallOn (axisRemainder n s L b η γ τ c R) M (Ioo (-1:ℝ) 1) ε := by
  obtain ⟨C,hC,decay⟩ := axisRemainder_decay hn hs hb cap η hg τ c R rn deg
  have meas (t : ℝ) : Measurable (fun x : ℝ => axisRemainder n s L b η γ τ c R t (x:ℂ)) := by
    unfold axisRemainder
    fun_prop
  obtain ⟨M,hM,tail⟩ := QuadraticTails.common_cutoff _ meas hC decay hε
  exact ⟨M,hM,fun t ht => tail t (abs_lt.mpr ht)⟩

/-- Conversion of the last tail-budget inequality from signed allocation
arithmetic to the polynomial exponents used in the actual estimate. -/
theorem admissible_tail_budget {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) :
    let A := Allocation.parameters D m r rule
    A.qStar.toNat+2 ≤ A.n.toNat+(A.b.toNat+1)*A.s.toNat := by
  let A := Allocation.parameters D m r rule
  have tests := of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  obtain ⟨_,_,_,_,hn,_,hk,hb,_,tail,_⟩ := tests
  change 2≤A.n at hn
  change A.k≤A.q-A.n at hk
  change (rule.order:ℤ)+1≤A.b at hb
  change A.qStar-A.n+2≤(A.b+1)*A.s at tail
  have kp : 0≤A.k := by dsimp [A,Allocation.parameters]; split <;> omega
  have star : A.q≤A.qStar := by dsimp [A,Allocation.parameters]; split <;> omega
  have sp := admissible_tail_positive ok
  change 0<A.s.toNat at sp
  have bound : A.qStar+2≤A.n+(A.b+1)*A.s := by linarith
  have bn : (A.b.toNat:ℤ)=A.b := Int.toNat_of_nonneg (by omega)
  have sn : (A.s.toNat:ℤ)=A.s := Int.toNat_of_nonneg (by omega)
  have nn : (A.n.toNat:ℤ)=A.n := Int.toNat_of_nonneg (by omega)
  have qn : (A.qStar.toNat:ℤ)=A.qStar := Int.toNat_of_nonneg (by omega)
  rw [← bn,← sn,← nn,← qn] at bound
  exact_mod_cast bound

end Waterdrop.Pencil
