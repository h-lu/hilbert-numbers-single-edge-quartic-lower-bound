module

public import PlanarDynamics.RadialGraph
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic

/-! A first-ray return with positive angular velocity is a single radial graph.
The angle comes from the imaginary part of the integral of γ′/γ. Tau Ceti's
exponential endpoint identity fixes the phase along the entire flight. -/

@[expose] public noncomputable section

namespace PlanarDynamics

open Set MeasureTheory
open scoped Interval

/-- The determinant of position and velocity in the real oriented plane. -/
def angularDet (z v : ℂ) : ℝ := z.re * v.im - z.im * v.re

theorem angularVelocity_eq {z v : ℂ} : (v / z).im = angularDet z v / Complex.normSq z := by
  rw [Complex.div_im, angularDet, sub_div]
  ring

/-- On a compact regular flight, the imaginary logarithmic derivative gives
a real lifted phase, including ordinary derivatives at the two endpoints. -/
theorem compact_flight_angle {a b : ℝ} (hab : a ≤ b) {γ : ℝ → ℂ}
    (hC : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 γ t) (hn : ∀ t ∈ Icc a b, γ t ≠ 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ t ∈ Icc a b, direction (γ t) = Circle.exp (θ t)) ∧
      (∀ t ∈ Icc a b, HasDerivAt θ (angularDet (γ t) (deriv γ t) / Complex.normSq (γ t)) t) := by
  let W : ℝ → ℂ := fun t => deriv γ t / γ t
  have hcW : ContinuousOn W (Icc a b) := by
    intro t ht
    exact (((hC t ht).derivWithin (m := 0) (by norm_num)).continuousAt.div
      (hC t ht).continuousAt (hn t ht)).continuousWithinAt
  let V : ℝ → ℂ := fun t => W (projIcc a b hab t)
  have hV : Continuous V := (continuousOn_iff_continuous_domRestrict.mp hcW).comp continuous_projIcc
  have hVW {t : ℝ} (ht : t ∈ Icc a b) : V t = W t := by simp [V, projIcc_of_mem hab ht]
  let A : ℝ → ℂ := fun t => ∫ s in a..t, V s
  have hA (t : ℝ) : HasDerivAt A (V t) t :=
    intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable _ _)
      hV.aestronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt
  let φ := Complex.arg (direction (γ a) : ℂ)
  let θ : ℝ → ℝ := fun t => φ + (A t).im
  have hθ (t : ℝ) : HasDerivAt θ (V t).im t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hA t)).const_add φ
  refine ⟨θ, continuous_iff_continuousAt.mpr (fun t => (hθ t).continuousAt), ?_, ?_⟩
  · intro t ht
    have hsub : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hreg : ContDiffOn ℝ 1 γ (uIcc a t) := fun s hs => (hC s (hsub hs)).contDiffWithinAt
    have hAC := hreg.absolutelyContinuousOnInterval
    have hoff : (0 : ℂ) ∉ γ '' uIcc a t := by rintro ⟨s, hs, eq⟩; exact hn s (hsub hs) eq
    have he := hAC.exp_two_pi_I_mul_windingNumber hoff
    rw [hAC.windingNumber_eq_integral hoff, ← mul_assoc, mul_inv_cancel₀ Complex.two_pi_I_ne_zero,
      one_mul, sub_zero, sub_zero] at he
    have hconv : A t = ∫ s in a..t, (γ s - 0)⁻¹ * deriv γ s := by
      apply intervalIntegral.integral_congr
      intro s hs
      change V s = (γ s - 0)⁻¹ * deriv γ s
      rw [hVW (hsub hs), sub_zero]
      exact div_eq_inv_mul _ _
    rw [← hconv] at he
    have hγt := (eq_div_iff (hn a (left_mem_Icc.mpr hab))).mp he
    change direction (γ t) = Circle.exp (φ + (A t).im)
    rw [← hγt, direction_mul (Complex.exp_ne_zero _) (hn a (left_mem_Icc.mpr hab)), direction_cexp,
      Circle.exp_add, Circle.exp_arg, mul_comm]
  · intro t ht
    have he : (V t).im = angularDet (γ t) (deriv γ t) / Complex.normSq (γ t) := by
      rw [hVW ht]
      exact angularVelocity_eq
    exact he ▸ hθ t

/-- A genuine first-ray return plus a positive position/velocity determinant
on the open flight produces a radial graph without assuming angle witnesses. -/
theorem radialGraph_of_positive_first_ray_return {a b : ℝ} (hab : a < b) {γ : ℝ → ℂ}
    (hC : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 γ t) (hn : ∀ t ∈ Icc a b, γ t ≠ 0)
    (hd : ∀ t ∈ Ioo a b, 0 < angularDet (γ t) (deriv γ t)) (hloop : γ b = γ a)
    (hfirst : ∀ t ∈ Ioo a b, direction (γ t) ≠ direction (γ a)) :
    ∃ R : C(Circle, ℝ), (∀ u, 0 < R u) ∧ γ '' Icc a b = radialGraph R := by
  obtain ⟨θ, hc, hphase, hv⟩ := compact_flight_angle hab.le hC hn
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hm : StrictMonoOn θ (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    have htc := Ioo_subset_Icc_self ht
    rw [(hv t htc).deriv]
    exact div_pos (hd t ht) (Complex.normSq_pos.mpr (hn t htc))
  have hhit : Circle.exp (θ b) = Circle.exp (θ a) := by rw [← hphase b hb, hloop, hphase a ha]
  have havoid : ∀ t ∈ Ioo a b, Circle.exp (θ t) ≠ Circle.exp (θ a) := by
    intro t ht
    rw [← hphase t (Ioo_subset_Icc_self ht), ← hphase a ha]
    exact hfirst t ht
  exact radialGraph_of_one_turn hab (fun t ht => (hC t ht).continuousAt.continuousWithinAt)
    hn hloop hc.continuousOn hm hphase (angle_increment_of_first_ray_return hab hc.continuousOn hm hhit havoid)

end PlanarDynamics
