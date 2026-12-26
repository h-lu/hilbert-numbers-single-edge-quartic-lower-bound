module

public import Waterdrop.Dynamics.ExactCorrection
public import Waterdrop.Dynamics.PositiveVariation

@[expose] public section

/-! Polynomial moments over one physical period. The two moments of H_x
and H_y give the exact response to constant shifts of the numerator. -/

noncomputable section
namespace Waterdrop.Lens
open Set Function MeasureTheory MvPolynomial Hilbert16Target PlaneCurvature QuarticCompanion
open scoped ContDiff Topology

/-- Time integral of a polynomial observable on the same canonical
trajectory and time interval used by the first variation. -/
def orbitMoment (A : Waterdrop.Family) (p : Parameters) (c : Space) (P : QPoly) (h : ℝ) :=
  ∫ t in 0..turnTime A p c h, atPoint P (solutionValue (fieldValue (A.field 0)) (levelPath p c h 0) t)

theorem turnTime_congr {A B : Waterdrop.Family} (same : B.field 0=A.field 0) (p : Parameters) (c : Space) (h : ℝ) :
    turnTime B p c h=turnTime A p c h := by
  have w : turnSpeed B p c h=turnSpeed A p c h := funext fun _ => by simp only [turnSpeed,angularRate,same]
  rw [turnTime,turnTime,w]

theorem orbitMoment_congr {A B : Waterdrop.Family} (same : B.field 0=A.field 0)
    (p : Parameters) (c : Space) (P : QPoly) (h : ℝ) : orbitMoment B p c P h=orbitMoment A p c P h := by
  simp only [orbitMoment,turnTime_congr same,same]

variable {p : Parameters} {c : Space} (geo : EnergyGeometry p c) (A : Waterdrop.Family)
  (energy : A.H=p.H) (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z)
include geo energy speed

theorem EnergyGeometry.moment_angle (P : QPoly) {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) :
    orbitMoment A p c P h=∫ t in 0..2*Real.pi, atPoint P (levelPath p c h t)/turnSpeed A p c h t := by
  obtain ⟨γ,flight,integral⟩ := geo.oval_flight A energy speed hh
  unfold orbitMoment
  rw [flight.canonical]
  exact integral _ (smooth_atPoint P).continuous.continuousOn

theorem EnergyGeometry.smooth_moment (P : QPoly) : ContDiffOn ℝ ∞ (orbitMoment A p c P) (Ioo 0 (atPoint p.H c)) := by
  intro h hh
  have sm := SmoothPeriodIntegral.smooth_integral (p := h) (a := 0) (b := 2*Real.pi)
    (f := fun h t => atPoint P (levelPath p c h t)/turnSpeed A p c h t)
    (fun t _ => ((smooth_atPoint P).contDiffAt.comp (h,t) (geo.analytic_path hh)).div
      (geo.analytic_turnSpeed A hh) (geo.turnSpeed_pos A energy speed hh t).ne')
  apply ContDiffAt.contDiffWithinAt
  exact sm.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hh)
    (fun h hx => geo.moment_angle A energy speed P hx))

theorem EnergyGeometry.power_variation (a : ℕ) (k : ℚ) {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) :
    orbitVariation (A.powerCorrection a k) p c h=orbitVariation A p c h := by
  have same : (A.powerCorrection a k).field 0=A.field 0 := Family.field_zero_congr rfl rfl
  obtain ⟨γ,flight,_⟩ := geo.oval_flight A energy speed hh
  unfold orbitVariation
  rw [turnTime_congr same,same,flight.canonical]
  exact A.powerCorrection_closed a k flight.solves (flight.closes.trans flight.initial.symm)

theorem EnergyGeometry.translated_variation (s t : ℚ) {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) :
    orbitVariation (A.translate s t) p c h=orbitVariation A p c h+
      (s:ℝ)*orbitMoment A p c (pderiv 0 A.H) h+(t:ℝ)*orbitMoment A p c (pderiv 1 A.H) h := by
  have same : (A.translate s t).field 0=A.field 0 := Family.field_zero_congr rfl rfl
  obtain ⟨γ,fl,_⟩ := geo.oval_flight A energy speed hh
  let T := turnTime A p c h
  have integrable (P : QPoly) : IntervalIntegrable (fun u => atPoint P (γ u)) volume 0 T :=
    ((smooth_atPoint P).continuous.comp (continuous_iff_continuousAt.mpr fun u => (fl.solves u).continuousAt)).intervalIntegrable ..
  unfold orbitVariation orbitMoment
  rw [turnTime_congr same,same,fl.canonical,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (integrable _) ((integrable _).const_mul (s:ℝ)),
    ← intervalIntegral.integral_add ((integrable _).add ((integrable _).const_mul (s:ℝ))) ((integrable _).const_mul (t:ℝ))]
  apply intervalIntegral.integral_congr
  intro u _
  simp [Family.translate,Family.ratePoly,atPoint,toReal]
  ring

/-- All regular energies obey the same affine formula. The size of the
exact-form coefficient plays no role in the two translation errors. -/
theorem EnergyGeometry.corrected_variation (a : ℕ) (k s t : ℚ) {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) :
    orbitVariation ((A.powerCorrection a k).translate s t) p c h=orbitVariation A p c h+
      (s:ℝ)*orbitMoment A p c (pderiv 0 A.H) h+(t:ℝ)*orbitMoment A p c (pderiv 1 A.H) h := by
  have same : (A.powerCorrection a k).field 0=A.field 0 := Family.field_zero_congr rfl rfl
  rw [geo.translated_variation (A.powerCorrection a k) energy speed s t hh,geo.power_variation A energy speed a k hh,
    orbitMoment_congr same,orbitMoment_congr same]
  rfl

end Waterdrop.Lens
