module

public import Paper.Geometry.PolynomialJacobian
public import PlanarDynamics.FlightIntegral

@[expose] public section

/-! Displacement of a speed times a polynomial Hamiltonian vector field,
under an arbitrary perturbation in both components. -/

noncomputable section
namespace Waterdrop
open MvPolynomial Set MeasureTheory Hilbert16Target
open scoped ContDiff

abbrev QPoly := MvPolynomial (Fin 2) ℚ
abbrev RPoly := MvPolynomial (Fin 2) ℝ

def toReal : QPoly →+* RPoly := MvPolynomial.map (algebraMap ℚ ℝ)

def atPoint (p : QPoly) (z : Plane) : ℝ := eval z (toReal p)

structure Family where
  H : QPoly
  S : QPoly
  U : QPoly
  V : QPoly

namespace Family

def drift (A : Family) : Fin 2 → QPoly :=
  ![A.S * pderiv 1 A.H, -(A.S * pderiv 0 A.H)]

def perturbation (A : Family) : Fin 2 → QPoly := ![A.U,A.V]

def field (A : Family) (ε : ℝ) : PolynomialVectorField := fun i =>
  toReal (A.drift i) + C ε * toReal (A.perturbation i)

theorem rational_specialization (A : Family) (ε : ℚ) :
    A.field (ε : ℝ) = fun i => toReal (A.drift i + C ε * A.perturbation i) := by
  funext i
  simp [field,toReal]

def ratePoly (A : Family) : QPoly := pderiv 0 A.H * A.U + pderiv 1 A.H * A.V

/-- The exact differential identity before any division by the speed. -/
theorem energy_identity (A : Family) (ε : ℝ) (z : Plane) :
    atPoint A.S z * atPoint A.ratePoly z =
      atPoint A.V z * fieldValue (A.field ε) z 0 -
      atPoint A.U z * fieldValue (A.field ε) z 1 := by
  simp [fieldValue,field,perturbation,drift,ratePoly,atPoint]
  ring

theorem energy_derivative (A : Family) {ε t : ℝ} {γ : ℝ → Plane}
    (hγ : HasDerivAt γ (fieldValue (A.field ε) (γ t)) t) :
    HasDerivAt (fun s => atPoint A.H (γ s)) (ε*atPoint A.ratePoly (γ t)) t := by
  have hd := (Hilbert16.evalPDeriv (toReal A.H) (γ t)).1.comp_hasDerivAt t hγ
  convert hd using 1
  · rfl
  · simp [atPoint, ratePoly, fieldValue, field, drift, perturbation, Fin.sum_univ_two,
      toReal, MvPolynomial.pderiv_map]
    ring

/-- Integration holds for the closed interval ODE predicate used by first
returns. No extension of the trajectory past its lifetime is required. -/
theorem flight_displacement (A : Family) {ε T : ℝ} {γ : ℝ → Plane} (hT : 0 ≤ T)
    (hγ : IsIntegralCurveOn γ (fun _ => fieldValue (A.field ε)) (Icc 0 T)) :
    atPoint A.H (γ T) - atPoint A.H (γ 0) = ε * ∫ t in 0..T, atPoint A.ratePoly (γ t) := by
  have cont (p : QPoly) : ContinuousOn (fun t => atPoint p (γ t)) (Icc 0 T) :=
    ((AnalyticOnNhd.eval_mvPolynomial (toReal p)).contDiff (n := 1)).continuous.comp_continuousOn
      (fun t ht => (hγ t ht).continuousWithinAt)
  have diff (t : ℝ) (ht : t ∈ Ioo 0 T) := A.energy_derivative
    ((hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have integ : IntervalIntegrable (fun t => atPoint A.ratePoly (γ t)) volume 0 T :=
    ((uIcc_of_le hT).symm ▸ cont A.ratePoly).intervalIntegrable
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (cont A.H) diff
    (integ.const_mul ε)
  rw [intervalIntegral.integral_const_mul] at ftc
  exact ftc.symm

/-- The value at ε=0 of this integral is the first variation. Positive
speed is required only along the chosen flight for the one-form formula. -/
theorem rate_integral_eq_oneForm (A : Family) (ε T : ℝ) (γ : ℝ → Plane)
    (hS : ∀ t ∈ uIcc 0 T, atPoint A.S (γ t) ≠ 0) :
    (∫ t in 0..T, atPoint A.ratePoly (γ t)) = ∫ t in 0..T,
      (atPoint A.V (γ t) * fieldValue (A.field ε) (γ t) 0 -
       atPoint A.U (γ t) * fieldValue (A.field ε) (γ t) 1) / atPoint A.S (γ t) := by
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [← A.energy_identity, mul_div_cancel_left₀ _ (hS t ht)]

/-- After rescaling the actual flight to [0,1], the polynomial rate is
jointly C¹ even at ε=0. -/
theorem regular_normalized_integral (A : Family)
    {U : Set (ℝ × ℝ)} {V : Set ((ℝ × ℝ) × ℝ)}
    {φ : (ℝ × ℝ) × ℝ → Plane} {τ : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ V) (hτ : ContDiffOn ℝ 1 τ U)
    (hstay : ∀ q ∈ U, ∀ u ∈ Icc (0:ℝ) 1, (q,u*τ q) ∈ V) :
    ContDiffOn ℝ 1 (fun q => ∫ t in 0..τ q, atPoint A.ratePoly (φ (q,t))) U := by
  apply PlanarDynamics.contDiffOn_integral_to_time (f := fun z => atPoint A.ratePoly (φ z)) hU hτ _ hstay
  exact (AnalyticOnNhd.eval_mvPolynomial (toReal A.ratePoly)).contDiff.comp_contDiffOn hφ

end Family
end Waterdrop
