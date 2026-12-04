module

public import Waterdrop.Pencil.Rescaling
public import Mathlib

/-! Stability of the off-node factor at τ=0. The radius for avoiding
nonzero critical values works for any complex polynomial. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Complex Set Filter
open scoped Polynomial Topology

/-- A small punctured disk about a critical value contains only regular
values. The center here is zero and may itself be singular. -/
theorem simple_small_values {p : ℂ[X]} (hp : p.derivative ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < δ →
      ∀ w : ℂ, p.eval w = z → p.derivative.eval w ≠ 0 := by
  let bad := (p.derivative.roots.toFinset.image p.eval).erase 0
  have avoids : (bad : Set ℂ)ᶜ ∈ 𝓝 0 :=
    (bad.finite_toSet.isClosed.isOpen_compl).mem_nhds (by simp [bad])
  obtain ⟨δ,hδ,inside⟩ := Metric.mem_nhds_iff.mp avoids
  refine ⟨δ,hδ,?_⟩
  intro z hn hz w hw crit
  have hit : z ∈ bad := Finset.mem_erase.mpr ⟨hn,Finset.mem_image.mpr
    ⟨w,Multiset.mem_toFinset.mpr ((mem_roots hp).mpr crit),hw⟩⟩
  exact inside (by simpa [Metric.mem_ball,dist_zero_right] using hz) hit

def tailBase (k : ℕ) : ℂ[X] := X*(1-C I*X)^k

theorem tailBase_eval (k : ℕ) (w : ℂ) : (tailBase k).eval w = w*(1-I*w)^k := by
  simp [tailBase]

private theorem tail_derivative_ne (k : ℕ) : (tailBase k).derivative ≠ 0 := by
  intro h
  have e := congrArg (Polynomial.eval (0:ℂ)) h
  simp [tailBase,derivative_mul] at e

/-- For all real inputs in the given bounded range, the tail equation
w(1-iw)^k=γ(t-Z) has only simple roots strictly below the real axis.
This includes the multiple limiting cluster at -i when k>1. -/
theorem tail_simple_below (k : ℕ) {Z : ℂ} (hZ : 0 < Z.im) {R : ℝ} (hR : 0 ≤ R) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Ioo 0 γ₀, ∀ t : ℝ, |t| ≤ R →
      ∀ w : ℂ, (tailBase k).eval w = (γ:ℂ)*((t:ℂ)-Z) →
        w.im < 0 ∧ (tailBase k).derivative.eval w ≠ 0 := by
  let B := R+‖Z‖+1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨rad,hrad,regular⟩ := simple_small_values (tail_derivative_ne k)
  let f := fun w : ℂ => ((1-I*w)^k)⁻¹
  have hf : ContinuousAt f 0 := by dsimp [f]; fun_prop (disch := simp)
  obtain ⟨d,hd,near⟩ := (Metric.continuousAt_iff.mp hf) (Z.im/B) (div_pos hZ hB)
  refine ⟨min rad d/B,div_pos (lt_min hrad hd) hB,?_⟩
  intro γ hγ t ht w hw
  have bound : ‖(t:ℂ)-Z‖ ≤ B := by
    refine (norm_sub_le ..).trans ?_
    simp only [norm_real,Real.norm_eq_abs]
    dsimp [B]; linarith
  have small := (lt_div_iff₀ hB).mp hγ.2
  have scale : ‖(γ:ℂ)*((t:ℂ)-Z)‖ ≤ γ*B := by
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hγ.1]
    exact mul_le_mul_of_nonneg_left bound hγ.1.le
  have shift : (t:ℂ)-Z ≠ 0 := by
    intro e
    have := congrArg Complex.im e
    simp at this
    linarith
  have hg : (γ:ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ.1.ne'
  refine ⟨?_,regular _ (mul_ne_zero hg shift) (scale.trans_lt (lt_min_iff.mp small).1) w hw⟩
  rw [tailBase_eval] at hw
  by_contra! hup
  have factor : 1 ≤ ‖1-I*w‖ := by
    have h := re_le_norm (1-I*w)
    simp [mul_re] at h
    linarith
  have power : 1 ≤ ‖(1-I*w)^k‖ := by rw [norm_pow]; exact one_le_pow₀ factor
  have hw' : ‖w‖ < d := calc
    ‖w‖ ≤ ‖w*(1-I*w)^k‖ := by rw [norm_mul]; exact le_mul_of_one_le_right (norm_nonneg _) power
    _ ≤ γ*B := hw ▸ scale
    _ < d := (lt_min_iff.mp small).2
  have hf' : ‖f w-1‖ < Z.im/B := by
    have e := near (by simpa [dist_zero_right] using hw')
    simpa [dist_eq_norm,f] using e
  have hn : (1-I*w)^k ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one power)
  have identity : w/(γ:ℂ)-((t:ℂ)-Z) = ((t:ℂ)-Z)*(f w-1) := by
    have frac : w/(γ:ℂ) = ((t:ℂ)-Z)/(1-I*w)^k :=
      (div_eq_div_iff hg hn).mpr (by rw [hw]; ring)
    rw [frac]
    simp only [f,div_eq_mul_inv]
    ring
  have upper : ‖w/(γ:ℂ)-((t:ℂ)-Z)‖ < Z.im := by
    rw [identity,norm_mul]
    calc
      _ ≤ B*‖f w-1‖ := mul_le_mul_of_nonneg_right bound (norm_nonneg _)
      _ < B*(Z.im/B) := mul_lt_mul_of_pos_left hf' hB
      _ = Z.im := by field_simp
  have absIm := (im_le_norm (w/(γ:ℂ)-((t:ℂ)-Z))).trans_lt upper
  simp [div_ofReal_im] at absIm
  exact (not_lt_of_ge (div_nonneg hup hγ.1.le)) (by linarith)

/-- At τ=0, the entire zero-node cluster factors out of the actual
polynomial pencil. The input offset in the tail is its *last* center. -/
theorem pencil_zero_scale (n s : ℕ) (Z c : ℕ → ℂ) (γ t : ℂ) :
    pencilPoly n s Z c γ 0 t =
      X^n * (tailPoly s γ + C (Z n - t)) := by
  let a := fun i : ℕ => c i * (0:ℂ)^(n-i)
  have nodes (J : Finset ℕ) (hJ : J ⊆ Finset.range n) :
      Lagrange.nodal J a = X^J.card := by
    unfold Lagrange.nodal
    calc
      _ = ∏ _i ∈ J, (X : ℂ[X]) := Finset.prod_congr rfl (fun i hi => by
        have hi' := Finset.mem_range.mp (hJ hi)
        simp [a,zero_pow (by omega : n-i ≠ 0)])
      _ = _ := by simp
  have terms (i : ℕ) (hi : i ∈ Finset.range n) :
      C (jump Z i)*X*Lagrange.nodal ((Finset.range n).erase i) a = X^n*C (jump Z i) := by
    rw [nodes _ (Finset.erase_subset ..),Finset.card_erase_of_mem hi,Finset.card_range]
    have hn := Finset.mem_range.mp hi
    have e : n-1+1 = n := by omega
    calc
      _ = X^(n-1+1)*C (jump Z i) := by rw [pow_succ]; ring
      _ = _ := by rw [e]
  change Lagrange.nodal _ a * (C (Z 0)+_) + _ - C t*Lagrange.nodal _ a = _
  rw [nodes _ (by rfl : Finset.range n ⊆ Finset.range n),Finset.card_range,
    Finset.sum_congr rfl terms,← Finset.mul_sum,← map_sum]
  simp only [jump,Finset.sum_range_sub,map_sub]
  ring

theorem tail_equation {n s : ℕ} (Z c : ℕ → ℂ) {γ t w : ℂ} (hg : γ ≠ 0) (hw : w ≠ 0) :
    (pencilPoly n s Z c γ 0 t).IsRoot w ↔ (tailBase (s-1)).eval w = γ*(t-Z n) := by
  rw [pencil_zero_scale,IsRoot.def,eval_mul,eval_pow,eval_X,eval_add,eval_C,
    mul_eq_zero,or_iff_right (pow_ne_zero _ hw),tailBase_eval]
  simp only [tailPoly,eval_mul,eval_C,eval_X,eval_pow,eval_sub,eval_one]
  field_simp [hg]
  constructor <;> intro e <;> linear_combination e

theorem tailBase_degree (k : ℕ) : (tailBase k).natDegree = k+1 := by
  have first : (1-C I*X : ℂ[X]).natDegree = 1 := by
    have d := natDegree_C_mul_X I I_ne_zero
    exact (natDegree_sub_eq_right_of_natDegree_lt (by simp [d] : (1:ℂ[X]).natDegree < (C I*X).natDegree)).trans d
  have nz : (1-C I*X : ℂ[X]) ≠ 0 := by intro eq; simp [eq] at first
  rw [tailBase,natDegree_mul X_ne_zero (pow_ne_zero k nz),natDegree_pow,first,natDegree_X]
  omega

/-- The tail determines both the degree and the phase of the leading
coefficient of the pencil, independently of the nodes and input. -/
theorem pencil_degree_and_leadingCoeff (n : ℕ) {s : ℕ} (hs : 0 < s) (Z c : ℕ → ℂ) {γ : ℂ}
    (hg : γ ≠ 0) (τ t : ℂ) :
    (pencilPoly n s Z c γ τ t).natDegree = n+s ∧
      (pencilPoly n s Z c γ τ t).leadingCoeff = γ⁻¹*(-I)^(s-1) := by
  have tail : (tailPoly s γ).natDegree = s := by
    have e : tailPoly s γ = C γ⁻¹*tailBase (s-1) := by rw [tailPoly,tailBase,mul_assoc]
    rw [e,natDegree_C_mul (inv_ne_zero hg),tailBase_degree]
    omega
  let a := fun i : ℕ => c i*τ^(n-i)
  let A := Lagrange.nodal (Finset.range n) a
  have pre : (C (Z 0)+tailPoly s γ).natDegree = s := natDegree_C_add.trans tail
  have nz : C (Z 0)+tailPoly s γ ≠ 0 := by intro e; simp [e] at pre; omega
  have top : (A*(C (Z 0)+tailPoly s γ)).natDegree = n+s := by
    rw [natDegree_mul Lagrange.nodal_monic.ne_zero nz,pre,Lagrange.natDegree_nodal,Finset.card_range]
  have corrections := natDegree_sum_le_of_forall_le (Finset.range n)
    (fun i => C (jump Z i)*X*Lagrange.nodal ((Finset.range n).erase i) a) (n := n) (by
      intro i hi
      have u := natDegree_mul_le (p := C (jump Z i)*X) (q := Lagrange.nodal ((Finset.range n).erase i) a)
      have v := natDegree_mul_le (p := C (jump Z i)) (q := (X:ℂ[X]))
      simp only [Lagrange.natDegree_nodal,Finset.card_erase_of_mem hi,Finset.card_range] at u
      simp only [natDegree_C,natDegree_X,zero_add] at v
      have := Finset.mem_range.mp hi
      omega)
  have last : (C t * A).natDegree ≤ n := by
    simpa [A,Lagrange.natDegree_nodal] using (natDegree_mul_le (p := C t) (q := A))
  have smaller := lt_of_le_of_lt corrections (by omega : n < (A*(C (Z 0)+tailPoly s γ)).natDegree)
  have plus := natDegree_add_eq_left_of_natDegree_lt smaller
  have topSum := plus.trans top
  have below := lt_of_le_of_lt last (lt_of_lt_of_eq (by omega : n < n+s) topSum.symm)
  let P := A*(C (Z 0)+tailPoly s γ) +
    (∑ i ∈ Finset.range n, C (jump Z i)*X*Lagrange.nodal ((Finset.range n).erase i) a) - C t*A
  change P.natDegree = _ ∧ P.leadingCoeff = _
  refine ⟨(natDegree_sub_eq_left_of_natDegree_lt below).trans topSum,?_⟩
  have low : (C (Z 0)).natDegree < (tailPoly s γ).natDegree := by simp [tail,hs]
  have first : (1:ℂ[X]).natDegree < (C I*X).natDegree := by simp [natDegree_C_mul_X I I_ne_zero]
  rw [show P.leadingCoeff = _ from leadingCoeff_sub_of_degree_lt (degree_lt_degree below),
    leadingCoeff_add_of_degree_lt' (degree_lt_degree smaller),leadingCoeff_mul,
    show A.leadingCoeff=1 from Lagrange.nodal_monic.leadingCoeff,one_mul,
    leadingCoeff_add_of_degree_lt (degree_lt_degree low)]
  simp only [tailPoly,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one,leadingCoeff_pow,
    leadingCoeff_sub_of_degree_lt' (degree_lt_degree first)]

/-- For every input, the polynomial has exactly n+s complex roots with
multiplicity, even when the fixed nodes coincide. -/
theorem pencil_degree (n : ℕ) {s : ℕ} (hs : 0 < s) (Z c : ℕ → ℂ) {γ : ℂ}
    (hg : γ ≠ 0) (τ t : ℂ) :
    (pencilPoly n s Z c γ τ t).natDegree = n+s ∧
      (pencilPoly n s Z c γ τ t).roots.card = n+s := by
  have d := (pencil_degree_and_leadingCoeff n hs Z c hg τ t).1
  exact ⟨d,IsAlgClosed.card_roots_eq_natDegree.trans d⟩

end Waterdrop.Pencil
