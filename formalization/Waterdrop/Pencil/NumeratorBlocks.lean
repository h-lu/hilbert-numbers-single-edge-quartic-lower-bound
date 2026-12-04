module

public import Waterdrop.Pencil.PhysicalTrace
public import Waterdrop.Algebra.ProjectionDegrees
public import Waterdrop.Allocation.SpatialBudget

/-! Spatial degree accounting for the actual Hermite numerator of a matched
row. When the tail order is odd, its leading phase is real and the imaginary
part loses the precise degree needed by the raised q-star allocation. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Finset ResidueWeights HermiteJet RealAxis Lens Lens.BottomTrace PlanarDynamics Set
open scoped Polynomial

theorem fixedPoly_imag_degree {n s : ℕ} (hs : 0 < s) (η : ℝ) {γ : ℝ} (hg : γ≠0) (τ : ℝ) :
    let F := fixedPoly n s η γ τ
    F.natDegree=n+s ∧ (imag F).natDegree≤n+s ∧
      (s%2=1 → (imag F).natDegree<n+s) := by
  intro F
  obtain ⟨deg,lead⟩ := pencil_degree_and_leadingCoeff n hs (platform n η)
    (fun i => (nodeSign n (i+1):ℂ)) (Complex.ofReal_ne_zero.mpr hg) (τ:ℂ) 0
  change F.natDegree=n+s at deg
  change F.leadingCoeff=(γ:ℂ)⁻¹*(-Complex.I)^(s-1) at lead
  have im := (natDegree_le_natDegree (degree_imag_le F)).trans_eq deg
  refine ⟨deg,im,?_⟩
  intro odd
  have powId : s-1=2*(s/2) := by omega
  have phase : (-Complex.I)^2=(-1:ℂ) := by norm_num
  have realCoeff : (imag F).coeff (n+s)=0 := by
    rw [coeff_imag,← deg,← leadingCoeff,lead,powId,pow_mul,phase]
    rw [show (-1:ℂ)=((-1:ℝ):ℂ) by norm_num,← Complex.ofReal_pow,← Complex.ofReal_inv,← Complex.ofReal_mul]
    rfl
  have h := natDegree_le_pred im realCoeff
  omega

/-- The strict trace-capacity inequalities apply directly to the rescaled
rational coefficients, including zero blocks. -/
def NumeratorBudgets (D m : ℕ) (r : Region) (rule : Allocation.Rule) (V : ℚ[X][X]) : Prop :=
  V.natDegree<rule.order+2 ∧ ∀ i : Fin (rule.order+2),
    ((V.coeff i).natDegree:ℤ) < Allocation.traceBudget m r (Allocation.spatialBudget D m r i)

theorem actual_numerator_budgets {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule=true) (η : ℝ) {γ τ : ℝ} (hg : 0<γ) (hτ : τ∈Set.Ioo 0 1)
    (R : ℝ[X]) (G : ℂ[X]) (c : ℝ) (Vb : ℚ[X][X]) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let s := A.s.toNat
    let L := rule.order
    let V := bottomNumerator n s L η γ τ c R G
    R.natDegree=numeratorDegree n L A.qStar.toNat →
    lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*G-1 →
    (((V.coeff (L+1)).natDegree:ℤ)+1≤A.last) →
    (∀ i, (Vb.coeff i).degree=(V.coeff i).degree) → NumeratorBudgets D m r rule Vb := by
  intro A n s L V degree inv last degrees
  let P := nodal (range n) (fixedNode n τ)
  let B := fixedDivisor n L τ
  let F := fixedPoly n s η γ τ
  have tests := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have nmin : 2≤A.n := tests.2.2.2.2.1
  have qmin : A.k≤A.q-A.n := tests.2.2.2.2.2.2.1
  have kmin : 0≤A.k := by dsimp [A,Allocation.parameters]; split <;> omega
  have ledger : A.q+A.n+A.s=A.W-1 := tests.2.2.2.2.2.2.2.2.1
  have hs : 0<s := admissible_tail_positive ok
  have hn : 0 < n := by dsimp [n]; omega
  have order : 2≤L := by cases rule <;> decide
  have ns : (n:ℤ)=A.n := by dsimp [n]; omega
  have ss : (s:ℤ)=A.s := by dsimp [s] at hs ⊢; omega
  have pdeg : P.natDegree=n := by simp [P,natDegree_nodal]
  have bm : B.Monic := (nodal_monic.pow L).mul nodal_monic
  have bdeg : B.natDegree=L*n+(Allocation.marked n).length := by
    rw [show B=P^L*nodal (markedNodes n) (fixedNode n τ) from rfl,
      natDegree_mul (pow_ne_zero _ nodal_monic.ne_zero) nodal_monic.ne_zero,
      natDegree_pow,pdeg,natDegree_nodal,markedNodes_card]
  have bd : 0<B.natDegree := bdeg ▸ Nat.add_pos_left (Nat.mul_pos (by omega) hn) _
  have top := ReducedBlocks.highest_real (filter_subset (fun i => i+1 ∈ Allocation.marked n) (range n))
    (fixedNode_distinct n hτ).1 F G R L inv (fixedPoly_node_conditions n s η γ hτ).2
  obtain ⟨fd,im,odd⟩ := fixedPoly_imag_degree (n := n) hs η hg.ne' τ
  change imag (block (lift B) (lift P) G (lift R) L)=0 at top
  change F.natDegree=n+s at fd
  have degEq (i : ℕ) := natDegree_eq_of_degree_eq (degrees i)
  have input : V.natDegree≤L+1 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show L≠0 by omega)
    change (projected P B R F G c L).natDegree≤L+1
    rw [hk] at top ⊢
    exact input_degree P B R F G c k top
  constructor
  · have h : Vb.natDegree≤L+1 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i h
      apply degree_eq_bot.mp
      rw [degrees,coeff_eq_zero_of_natDegree_lt (input.trans_lt h),degree_zero]
    omega
  intro i
  rw [degEq]
  have hi : (i:ℕ)≤L+1 := by have := i.isLt; omega
  have slot := (Allocation.spatialBudget_spec ok hi).2
  by_cases highest : (i:ℕ)=L+1
  · rw [highest] at slot ⊢
    rw [slot]
    change _ < Allocation.traceBudget m r (A.p-((L+1:ℕ):ℤ)*((m:ℤ)+1))
    push_cast
    change _ < A.last
    omega
  have lower : (i:ℕ)≤L := by omega
  by_cases zero : (i:ℕ)=0
  · have w := Allocation.constant_speed_room ok
    change 2*A.n+2*A.s<A.W at w
    have wp : 0<A.W := by omega
    have room : 2*n+min 2 (L+1-0)*s≤A.W.toNat := by
      rw [min_eq_left (by omega : 2≤L+1-0)]
      omega
    have src : R.natDegree+(imag F).natDegree<B.natDegree+A.W.toNat := by
      rw [degree,numeratorDegree,bdeg]
      have star : A.qStar=A.q+(if A.s%2=1 ∧ A.q-A.n+3≤(A.b+1)*A.s then 1 else 0) := rfl
      split at star
      · rename_i raised
        have cut := odd (by omega)
        change (imag F).natDegree < n+s at cut
        omega
      · change (imag F).natDegree ≤ n+s at im
        omega
    have hb := Projection.projected_block_lt c hn pdeg.le fd.le bm bd order (by omega : 0≤L) top room (fun _ => src)
    rw [zero] at slot ⊢
    rw [slot]
    simp only [Nat.cast_zero,zero_mul,sub_zero]
    change (((projected P B R F G c L).coeff 0).natDegree:ℤ)<A.W
    omega
  · have cap := Allocation.middle_room ok (Nat.pos_of_ne_zero zero) lower
    let N := 2*n+min 2 (L+1-(i:ℕ))*s
    have hb := Projection.projected_block_lt c hn pdeg.le fd.le bm bd order lower top (le_refl N)
      (fun e => (zero e).elim)
    have cast : (N:ℤ)=2*A.n+((min 2 (L+1-(i:ℕ)):ℕ):ℤ)*A.s := by
      dsimp [N]; push_cast [ns,ss,Nat.cast_sub hi]
      rfl
    change (((projected P B R F G c L).coeff i).natDegree:ℤ)<_
    exact (show _ < (N:ℤ) by exact_mod_cast hb).trans_le (cast ▸ cap)

/-- One pair of rational planar families realizes every coefficient to the
requested accuracy on the deformed bottom, including one input derivative. -/
def NumeratorLift (D m : ℕ) (r : Region) (rule : Allocation.Rule) (V : ℚ[X][X]) (ε : ℝ) : Prop :=
  ∃ α₀ > (0:ℝ), ∀ α : ℚ, 0<α → (α:ℝ)<α₀ → ∃ θ₀ > (0:ℝ), ∀ θ : ℚ, 0<θ → (θ:ℝ)<θ₀ →
    let p := Parameters.mk m ((m:ℤ)+1-r.nu).toNat α θ
    ∃ A B : Lens.ChordExtension.Family,
      (∀ i : Fin (rule.order+2), (A.coeff i).totalDegree ≤ Allocation.spatialBudget D m r i ∧
        (B.coeff i).totalDegree ≤ Allocation.spatialBudget D m r i) ∧
      (∀ k ≥ rule.order+2, A.coeff k=0 ∧ B.coeff k=0) ∧
      ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ t : ℝ, |t|≤1 →
        let E := fun u => readFamily p A B x u-evalRat V x u
        DifferentiableAt ℝ E t ∧ max |E t| |deriv E t| < ε

def MatchedNumerator (D m : ℕ) (r : Region) (rule : Allocation.Rule) (δ : ℝ)
    (η γ τ K : ℚ) (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]) : Prop :=
  let A := Allocation.parameters D m r rule
  let n := A.n.toNat
  let s := A.s.toNat
  let L := rule.order
  let Rr := R.map (Rat.castHom ℝ)
  let Gc := G.map CoefficientFields.gaussianRationals.subtype
  let J := fun t => imaginaryPeriod n s L η γ τ K t c (lift Rr) Gc
  0<η ∧ 0<γ ∧ (τ:ℝ)∈Set.Ioo 0 1 ∧ 0<K ∧
  ∃ v : Fin (Allocation.rowCount A rule).toNat → ℝ, Function.Injective v ∧
    (∀ i, v i ∈ Set.Ioo 0 (1/2:ℝ) ∧ J (v i)=0 ∧ deriv J (v i)≠0) ∧
    ∃ B : SignedBrackets J 0 (1/2) v, ∃ M : ℕ, 0<M ∧ ∃ (Vb Sb : ℚ[X][X]) (Q : ℝ[X]),
      (∀ x t : ℝ, evalRat Vb x t=M*readPoint (M*x) t (bottomNumerator n s L η γ τ c Rr Gc)) ∧
      (∀ x t : ℝ, evalRat Sb x t=Complex.normSq ((pencilAt n s η γ τ t).eval ((M*x:ℝ):ℂ))) ∧
      positiveOnEdge Sb (bracketInputs B) ∧ Nonempty (MatchedChord B A.b.toNat δ Vb Sb Q) ∧
      NumeratorBudgets D m r rule Vb ∧ ∀ ε : ℝ, 0<ε → NumeratorLift D m r rule Vb ε

/-- Simultaneous physical bottom traces for the actual constant, middle
and last blocks on the row carrying the counted simple contour zeros. -/
theorem admissible_bottom_numerator {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule=true) {δ : ℝ} (hp : 0<δ) :
    ∃ (η γ τ K : ℚ) (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]),
      MatchedNumerator D m r rule δ η γ τ K R c G := by
  obtain ⟨η,γ,τ,K,R,c,G,he,hg,hK,hτ,_,deg,_,_,inv,_,_,cap,v,inj,zeros,B,M,pos,Vb,Sb,Q,
    vread,sread,spos,degrees,_,_,chord⟩ := admissible_two_edge_comparison ok hp
  have hm := (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
  have fits := actual_numerator_budgets ok (η:ℝ) (by exact_mod_cast hg : 0<(γ:ℝ)) hτ
    (R.map (Rat.castHom ℝ)) (G.map CoefficientFields.gaussianRationals.subtype) c Vb
    ((natDegree_map_eq_of_injective (Rat.castHom ℝ).injective R).trans deg) inv cap degrees
  refine ⟨η,γ,τ,K,R,c,G,?_⟩
  unfold MatchedNumerator
  intro A n s L Rr Gc J
  refine ⟨he,hg,hτ,hK,v,inj,zeros,B,M,pos,Vb,Sb,Q,vread,sread,spos,chord,fits,?_⟩
  intro ε hε
  exact approximate_numerator hm r (fun i : Fin (rule.order+2) => Allocation.spatialBudget D m r i)
    (fun i => (Allocation.spatialBudget_spec ok (by have := i.isLt; omega : (i:ℕ)≤rule.order+1)).1)
    Vb fits.1 fits.2 hε

end Waterdrop.Pencil
