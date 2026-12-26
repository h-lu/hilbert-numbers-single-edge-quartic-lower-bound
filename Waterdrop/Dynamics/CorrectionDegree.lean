module

public import Waterdrop.Algebra.AffineDegree
public import Waterdrop.Dynamics.EquilibriumFactors

@[expose] public section

/-! Degree effects of the two Appendix E numerator corrections, measured
against the actual polynomials. The identification of those degrees with
the allocation budgets is a separate requirement of E.1. -/

noncomputable section
namespace Waterdrop
open Set MvPolynomial

/-- A genuine positive lens forces the normalization coefficient in the
Hamiltonian to be nonzero and its polynomial order to be at least two. -/
theorem Lens.EnergyGeometry.order_ge_two {p : Lens.Parameters} {c : PlaneCurvature.Space}
    (g : Lens.EnergyGeometry p c) : 2≤p.m := by
  by_contra! small
  have beta : p.β=0 := by simp [Lens.Parameters.β,Nat.choose_eq_zero_of_lt small]
  have zero : p.H=0 := by simp [Lens.Parameters.H,Lens.Parameters.Δ,beta]
  have pos := g.positive c g.center_mem
  simp [zero,atPoint,toReal] at pos

namespace Family

/-- Exponent in the plane case and in odd degree for the closed lens. -/
def correctionOrder (D m : ℕ) := if D%2=0 then m-1 else m+1

/-- At even degree the closed-lens construction proceeds directly to the
constant shifts. -/
def powerCoefficient (D : ℕ) (r : Region) (k : ℚ) :=
  if r=.closedLens ∧ D%2=0 then 0 else k

def appendixFamily (A : Family) (D m : ℕ) (r : Region) (k s t : ℚ) :=
  (A.powerCorrection (correctionOrder D m) (powerCoefficient D r k)).translate s t

@[simp] theorem powerCorrection_zero (A : Family) (a : ℕ) : A.powerCorrection a 0=A := by
  simp [powerCorrection]

@[simp] theorem translate_zero (A : Family) : A.translate 0 0=A := by simp [translate]

theorem even_closed_family (A : Family) {D : ℕ} (even : D%2=0) (m : ℕ) (k s t : ℚ) :
    A.appendixFamily D m .closedLens k s t=A.translate s t := by
  simp [appendixFamily,powerCoefficient,even]

theorem plane_order_eq_budget {D m : ℕ} (hm : 1 ≤ m) :
    (correctionOrder D m : ℤ)=Allocation.numeratorBudget D .plane-(Allocation.evenDegree D-m) := by
  unfold correctionOrder Allocation.numeratorBudget Allocation.evenDegree
  split <;> dsimp only <;> omega

theorem selected_plane_order {p : Lens.Parameters} {c : PlaneCurvature.Space} (g : Lens.EnergyGeometry p c) (D : ℕ) :
    (correctionOrder D p.m : ℤ)=Allocation.numeratorBudget D .plane-(Allocation.evenDegree D-p.m) :=
  plane_order_eq_budget (le_trans (by decide : 1≤2) g.order_ge_two)

/-- A single arbitrarily large rational coefficient avoids leading
cancellation in both components, also after any constant shifts. -/
theorem large_power_degree (A : Family) (speed : A.S≠0) (n : ℕ) (L : ℚ) :
    ∃ k>max 0 L, ∀ (s t : ℚ) (j : Fin 2),
      (((A.powerCorrection n k).translate s t).perturbation j).totalDegree=
        max (A.perturbation j).totalDegree (A.S.totalDegree+n) := by
  let P := fun i : Fin 2 => A.S*(X i)^n
  have nz (i : Fin 2) : P i≠0 := mul_ne_zero speed (pow_ne_zero _ (X_ne_zero i))
  have deg (i : Fin 2) : (P i).totalDegree=A.S.totalDegree+n := by
    dsimp only [P]
    rw [totalDegree_mul_of_isDomain speed (pow_ne_zero _ (X_ne_zero i)),totalDegree_X_pow]
  let bad := fun (f : QPoly) (i : Fin 2) => {k : ℚ | (f-C k*P i).totalDegree<(P i).totalDegree}
  have finite := ((AffineDegree.drop_subsingleton A.U (P 1) (nz 1)).finite).union
    ((AffineDegree.drop_subsingleton A.V (P 0) (nz 0)).finite)
  obtain ⟨k,hk,keep⟩ := (Set.Ioo_infinite (lt_add_one (max (0:ℚ) L))).exists_notMem_finite finite
  have good (f : QPoly) (i : Fin 2) (h : k∉bad f i) (s : ℚ) :
      (f-C k*A.S*X i^n+C s).totalDegree=max f.totalDegree (A.S.totalDegree+n) := by
    rw [AffineDegree.translate_degree,mul_assoc,← deg i]
    exact AffineDegree.degree_of_no_drop f (P i) k (le_of_not_gt h)
  refine ⟨k,hk.1,?_⟩
  intro s t j
  fin_cases j
  · exact good A.U 1 (fun h => keep (Or.inl h)) s
  · exact good A.V 0 (fun h => keep (Or.inr h)) t

theorem appendix_degrees (A : Family) (speed : A.S≠0) (D m : ℕ) (r : Region) (L : ℚ) :
    ∃ k>max 0 L, ∀ (s t : ℚ) (j : Fin 2), ((A.appendixFamily D m r k s t).perturbation j).totalDegree=
      if r=.closedLens ∧ D%2=0 then (A.perturbation j).totalDegree
      else max (A.perturbation j).totalDegree (A.S.totalDegree+correctionOrder D m) := by
  obtain ⟨k,hk,good⟩ := A.large_power_degree speed (correctionOrder D m) L
  refine ⟨k,hk,?_⟩
  intro s t j
  by_cases off : r=.closedLens ∧ D%2=0
  · simp only [ite_eq_left off,appendixFamily,powerCoefficient,powerCorrection_zero]
    fin_cases j <;> apply AffineDegree.translate_degree
  · simpa only [ite_eq_right off,appendixFamily,powerCoefficient] using good s t j

theorem degree_toReal (P : QPoly) : (toReal P).totalDegree=P.totalDegree := by
  simp only [totalDegree,toReal,support_map_of_injective _ (algebraMap ℚ ℝ).injective]

/-- For all sufficiently small positive real parameters both components
attain the maximum of their actual drift and numerator degrees. -/
theorem field_degrees_near_zero (A : Family) :
    ∃ d>0, ∀ ε∈Ioo 0 d, ∀ j, (A.field ε j).totalDegree=max (A.drift j).totalDegree (A.perturbation j).totalDegree := by
  let bad := fun j : Fin 2 => {ε : ℝ | (A.field ε j).totalDegree≠max (A.drift j).totalDegree (A.perturbation j).totalDegree}
  have fin (j : Fin 2) : (bad j).Finite := by
    simpa only [bad,field,degree_toReal] using AffineDegree.finite_exceptions (toReal (A.drift j)) (toReal (A.perturbation j))
  obtain ⟨d,dp,good⟩ := FactorExceptions.positive_gap (finite_iUnion fin)
  refine ⟨d,dp,?_⟩
  intro ε he j
  by_contra ne
  exact good ε he (mem_iUnion.mpr ⟨j,ne⟩)

end Family
end Waterdrop
