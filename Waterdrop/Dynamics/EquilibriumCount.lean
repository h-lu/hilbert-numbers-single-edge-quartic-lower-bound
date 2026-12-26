module

public import Waterdrop.Algebra.PlaneIntersection
public import Waterdrop.Dynamics.EquilibriumContinuation
public import Waterdrop.Dynamics.EquilibriumFactors

@[expose] public section

/-! Real equilibria inject into the complex common zero set of the actual
components. Their coprimality and the three local branches give both
bounds of Appendix E.3. -/

noncomputable section
namespace Waterdrop
open Set Function MvPolynomial Hilbert16Target

theorem Family.equilibria_bezout (A : Family) {ε : ℝ}
    (rel : IsRelPrime (A.complexField ε 0) (A.complexField ε 1)) :
    (equilibria (A.field ε)).Finite ∧ (equilibria (A.field ε)).ncard≤
      (A.field ε 0).totalDegree*(A.field ε 1).totalDegree := by
  let v := fun (z : Plane) (j : Fin 2) => (z j : ℂ)
  have inj : Injective v := fun _ _ eq => funext fun j => Complex.ofReal_injective (congrFun eq j)
  have roots (j) (z) (hz : z∈equilibria (A.field ε)) : eval (v z) (A.complexField ε j)=0 := by
    have eq : eval z (A.field ε j)=0 := congrFun hz j
    rw [show eval (v z) (A.complexField ε j)=(algebraMap ℝ ℂ) (eval z (A.field ε j)) from
      (map_eval (algebraMap ℝ ℂ) z _).symm,eq,map_zero]
  have bound := AffineIntersection.finite_ncard_common_points inj rel (roots 0) (roots 1)
  simpa only [Family.complexField,totalDegree,support_map_of_injective _ (algebraMap ℝ ℂ).injective] using bound

theorem LocalEquilibria.three_le_ncard {X K q a b} (localE : LocalEquilibria X K q a b)
    (finite : (equilibria X).Finite) : 3≤(equilibria X).ncard := by
  have sub : ({q,a,b} : Set Plane)⊆equilibria X := localE.count ▸ inter_subset_left
  have bound := ncard_le_ncard sub finite
  obtain ⟨qa,qb,ab⟩ := localE.distinct
  have off : q∉({a,b}:Set Plane) := by simp [qa,qb]
  rw [ncard_insert_of_notMem off,ncard_pair ab] at bound
  exact bound

end Waterdrop
