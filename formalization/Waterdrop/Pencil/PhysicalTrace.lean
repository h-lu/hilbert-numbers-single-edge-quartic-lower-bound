module

public import Waterdrop.Pencil.TwoEdgeComparison
public import Waterdrop.Lens.TraceInput

/-! The top numerator block of the same rational row used by the contour
comparison. The degree saving (3.6) pays exactly the last trace budget. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Set RealAxis PlanarDynamics Lens Lens.ChordExtension Lens.BottomTrace
open scoped Polynomial

/-- The matched contour row and the physical realization of its last spatial block. -/
def TopBlockOnMatchedRow (D m : ℕ) (r : Region) (rule : Allocation.Rule) (δ : ℝ)
    (η γ τ K : ℚ) (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]) : Prop :=
  let A := Allocation.parameters D m r rule
  let n := A.n.toNat
  let s := A.s.toNat
  let L := rule.order
  let d := ((m:ℤ)+1-r.nu).toNat
  let budget := (A.p-((L:ℤ)+1)*((m:ℤ)+1)).toNat
  let Rr := R.map (Rat.castHom ℝ)
  let Gc := G.map CoefficientFields.gaussianRationals.subtype
  let J := fun t => imaginaryPeriod n s L η γ τ K t c (ResidueWeights.lift Rr) Gc
  ∃ v : Fin (Allocation.rowCount A rule).toNat → ℝ, Function.Injective v ∧
    (∀ i, v i ∈ Ioo 0 (1/2:ℝ) ∧ J (v i)=0 ∧ deriv J (v i)≠0) ∧
  ∃ B : SignedBrackets J 0 (1/2) v, ∃ M : ℕ, 0<M ∧ ∃ (Vb Sb : ℚ[X][X]) (Q : ℝ[X]),
    (∀ x t : ℝ, evalRat Vb x t = M*readPoint (M*x) t (bottomNumerator n s L η γ τ c Rr Gc)) ∧
    (∀ x t : ℝ, evalRat Sb x t = Complex.normSq ((pencilAt n s η γ τ t).eval ((M*x:ℝ):ℂ))) ∧
    Nonempty (MatchedChord B A.b.toNat δ Vb Sb Q) ∧
    (Vb.coeff (L+1)).natDegree+1+A.k.toNat+A.correction.toNat=2*n ∧
    ∀ ε : ℝ, 0<ε → BlockApproximation m d budget (Vb.coeff (L+1)) ε

theorem admissible_last_bottom_trace {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule=true) {δ : ℝ} (hδ : 0<δ) :
    ∃ (η γ τ K : ℚ) (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]),
      TopBlockOnMatchedRow D m r rule δ η γ τ K R c G := by
  obtain ⟨η,γ,τ,K,R,c,G,_,_,_,_,_,_,_,_,_,nz,saving,cap,v,inj,zeros,B,M,pos,Vb,Sb,Q,
    Vread,Sread,_,degrees,_,_,chord⟩ := admissible_two_edge_comparison ok hδ
  refine ⟨η,γ,τ,K,R,c,G,?_⟩
  unfold TopBlockOnMatchedRow
  intro A n s L d budget
  let V := lastCoefficient n s L η γ τ (R.map (Rat.castHom ℝ)) (G.map CoefficientFields.gaussianRationals.subtype) c
  have degree : (Vb.coeff (L+1)).degree=V.degree := degrees (L+1)
  have eqn : (Vb.coeff (L+1)).natDegree=V.natDegree := natDegree_eq_of_degree_eq_some (degree.trans (degree_eq_natDegree nz))
  have dom := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have hm : 2 ≤ m := dom.1
  have admiss : (m:ℤ)-1 ≤ A.p-((L:ℤ)+1)*((m:ℤ)+1) := dom.2.2.2.1
  have cast : (budget:ℤ)=A.p-((L:ℤ)+1)*((m:ℤ)+1) := by dsimp [budget]; omega
  have fits : m≤budget+1 := by omega
  have dp : 0<d := by cases r <;> dsimp [d,Region.nu] <;> omega
  have deg : (Vb.coeff (L+1)).natDegree < (TracePowers.indices m d budget).card := by
    rw [eqn]
    have h := TracePowers.card_eq_traceBudget hm fits r
    rw [cast] at h
    change ((TracePowers.indices m d budget).card:ℤ)=A.last at h
    change (V.natDegree:ℤ)+1≤A.last at cap
    omega
  refine ⟨v,inj,zeros,B,M,pos,Vb,Sb,Q,Vread,Sread,chord,?_,?_⟩
  · rw [eqn]; exact saving
  · intro ε hp
    exact approximate_block hm fits dp _ deg hp

end Waterdrop.Pencil
