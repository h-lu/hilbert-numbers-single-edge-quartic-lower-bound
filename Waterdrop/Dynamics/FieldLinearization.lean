module

public import Waterdrop.Dynamics.GraphLens
public import Waterdrop.Dynamics.FirstFlight

@[expose] public section

/-! The Jacobian of the actual polynomial field, jointly in its parameter
and position. At a critical point of the Hamiltonian the positive speed
enters the drift determinant by its square. -/

noncomputable section
namespace Waterdrop
open MvPolynomial Hilbert16Target Lens
open scoped ContDiff

def fieldDet (X : PolynomialVectorField) (z : Plane) : ℝ :=
  Matrix.det (fun i j : Fin 2 => eval z (pderiv j (X i)))

theorem polynomial_derivative_invertible (X : PolynomialVectorField) (z : Plane)
    (det : fieldDet X z≠0) : (fderiv ℝ (fieldValue X) z).IsInvertible := by
  let D := fderiv ℝ (fieldValue X) z
  have jet := (Hilbert16.polynomialJacobian X).2.1 z
  have regular : IsUnit D.toLinearMap.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← LinearMap.det_toMatrix',jet.2.2.2.1]
    exact det
  refine ⟨(LinearMap.equivOfIsUnitDet regular).toContinuousLinearEquiv,?_⟩
  ext u i
  exact congrFun (LinearMap.equivOfIsUnitDet_apply regular u) i

theorem Family.invertible_spatial_partial (A : Family) {ε : ℝ} {z : Plane} (h : fieldDet (A.field ε) z≠0) :
    (fderiv ℝ (fun q : ℝ×Plane => fieldValue (A.field q.1) q.2) (ε,z) ∘L
      ContinuousLinearMap.inr ℝ ℝ Plane).IsInvertible := by
  let F := fun q : ℝ×Plane => fieldValue (A.field q.1) q.2
  have full : HasFDerivAt F (fderiv ℝ F (ε,z)) (ε,z) := (A.smooth_field.differentiable (by simp) (ε,z)).hasFDerivAt
  have slice : HasFDerivAt (fieldValue (A.field ε)) (fderiv ℝ F (ε,z) ∘L .inr ℝ ℝ Plane) z :=
    full.comp (f:=fun y : Plane => (ε,y)) z (hasFDerivAt_prodMk_right ε z)
  change (fderiv ℝ F (ε,z) ∘L .inr ℝ ℝ Plane).IsInvertible
  rw [← slice.fderiv]
  exact polynomial_derivative_invertible _ _ h

theorem Family.continuous_fieldDet (A : Family) :
    Continuous (fun q : ℝ×Plane => fieldDet (A.field q.1) q.2) := by
  have part (i j : Fin 2) : Continuous (fun q : ℝ×Plane => eval q.2 (pderiv j (A.field q.1 i))) := by
    have ev (P : RPoly) : Continuous (fun q : ℝ×Plane => eval q.2 P) :=
      ((AnalyticOnNhd.eval_mvPolynomial P).contDiff (n:=1)).continuous.comp continuous_snd
    simp only [Family.field,map_add,pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,eval_C]
    exact (ev _).add (continuous_fst.mul (ev _))
  have expand (q : ℝ×Plane) := Matrix.det_fin_two (fun i j : Fin 2 => eval q.2 (pderiv j (A.field q.1 i)))
  simp_rw [fieldDet,expand]
  exact ((part 0 0).mul (part 1 1)).sub ((part 0 1).mul (part 1 0))

theorem Family.drift_det_at_critical (A : Family) {z : Plane} (crit : Critical A.H z) :
    fieldDet (A.field 0) z=(atPoint A.S z)^2*
      Matrix.det (fun i j : Fin 2 => atPoint (pderiv j (pderiv i A.H)) z) := by
  obtain ⟨hx,hy⟩ := crit
  unfold fieldDet
  rw [Matrix.det_fin_two (fun i j : Fin 2 => eval z (pderiv j (A.field 0 i))),
    Matrix.det_fin_two (fun i j : Fin 2 => atPoint (pderiv j (pderiv i A.H)) z)]
  simp only [atPoint,toReal,eval_map] at hx hy ⊢
  simp [Family.field,Family.drift,toReal,pderiv_map,hx,hy]
  ring

end Waterdrop
