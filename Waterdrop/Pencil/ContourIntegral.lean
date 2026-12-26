module

public import Waterdrop.Pencil.Teardrop
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The Cauchy kernel integrated along the actual parametrization (2.1).
The two arcs use opposite logarithm cuts. Their transition computes the
positive orientation and the period of each enclosed simple pole. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Complex Set MeasureTheory
open scoped Real

def cauchyKernel (K : ℝ) (z : ℂ) (x : ℝ) := deriv (contour K) x / (contour K x-z)

theorem cauchyKernel_integrable {K a b : ℝ} {z : ℂ}
    (avoid : ∀ x ∈ uIcc a b, contour K x ≠ z) :
    IntervalIntegrable (cauchyKernel K z) volume a b :=
  (((contour_smooth K).continuous_deriv (by simp)).continuousOn.div
    ((contour_smooth K).continuous.sub continuous_const).continuousOn
    (fun x hx => sub_ne_zero.mpr (avoid x hx))).intervalIntegrable

private theorem log_arc {f v : ℝ → ℂ} {a b : ℝ}
    (df : ∀ x, HasDerivAt f (v x) x) (cv : Continuous v)
    (cut : ∀ x ∈ uIcc a b, f x ∈ slitPlane) :
    (∫ x in a..b, v x/f x) = log (f b) - log (f a) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (df x).continuousAt)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => log (f x))
  · intro x hx
    simpa only [Function.comp_def,div_eq_mul_inv,mul_comm] using! (hasDerivAt_log (cut x hx)).comp x (df x)
  · exact (cv.continuousOn.div cf.continuousOn (fun x hx => slitPlane_ne_zero (cut x hx))).intervalIntegrable

private theorem pos_cut {K : ℝ} {z : ℂ} (hK : 0<K) (hz : z ∈ teardropInterior K) {x : ℝ} (hx : x ≤ 0) :
    contour K x-z ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  by_cases h : (contour K x-z).im = 0
  · left
    have y : (contour K x).im = z.im := sub_eq_zero.mp h
    have xbound := hz.2
    rw [← y,← contour_boundary_equation] at xbound
    have pos : 0≤(contour K x).re := by
      have one : 0≤1-x^2 := by linarith [(contour_coordinates K x).2,hz.1.1]
      rw [(contour_coordinates K x).1]
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hK.le) hx) one
    change 0<(contour K x).re-z.re
    nlinarith [sq_nonneg ((contour K x).re-z.re)]
  · exact Or.inr h

private theorem neg_cut {K : ℝ} {z : ℂ} (hK : 0<K) (hz : z ∈ teardropInterior K) {x : ℝ} (hx : 0≤x) :
    -(contour K x-z) ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  by_cases h : (contour K x-z).im = 0
  · left
    have y : (contour K x).im = z.im := sub_eq_zero.mp h
    have xbound := hz.2
    rw [← y,← contour_boundary_equation] at xbound
    have neg : (contour K x).re≤0 := by
      have one : 0≤1-x^2 := by linarith [(contour_coordinates K x).2,hz.1.1]
      rw [(contour_coordinates K x).1]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK.le) hx) one
    change 0 < -((contour K x).re-z.re)
    nlinarith [sq_nonneg ((contour K x).re-z.re)]
  · exact Or.inr (by simpa only [neg_im,neg_ne_zero] using h)

/-- The positively oriented simple-pole period for every point satisfying
the strict interior inequality in the manuscript. -/
theorem contour_integral_inside {K : ℝ} (hK : 0<K) {z : ℂ} (hz : z ∈ teardropInterior K) :
    (∫ x in (-1:ℝ)..1, cauchyKernel K z x) = 2*(Real.pi:ℂ)*I := by
  let f := fun x => contour K x-z
  let v := deriv (contour K)
  have cv : Continuous v := (contour_smooth K).continuous_deriv (by simp)
  have df (x : ℝ) : HasDerivAt f (v x) x :=
    ((contour_smooth K).differentiable (by simp) x).hasDerivAt.sub_const z
  have avoid (x : ℝ) : contour K x ≠ z := fun eq => contour_not_interior K x (eq ▸ hz)
  have right := log_arc (a := -1) (b := 0) df cv (fun x hx => pos_cut hK hz
    (by rw [uIcc_of_le (by norm_num : (-1:ℝ)≤0)] at hx; exact hx.2))
  have left := log_arc (a := 0) (b := 1) (fun x => (df x).neg) cv.neg (fun x hx => neg_cut hK hz
    (by rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx; exact hx.1))
  change (∫ x in (0:ℝ)..1, -(v x)/ -(f x)) = log (-(f 1))-log (-(f 0)) at left
  simp only [neg_div_neg_eq] at left
  have iRight := cauchyKernel_integrable (K := K) (z := z) (a := -1) (b := 0) fun x _ => avoid x
  have iLeft := cauchyKernel_integrable (K := K) (z := z) (a := 0) (b := 1) fun x _ => avoid x
  have closed : f (-1) = f 1 := congrArg (· - z) (contour_closed K)
  have top : 0 < (f 0).im := by
    change 0 < (contour K 0).im-z.im
    rw [(contour_coordinates K 0).2]
    linarith [hz.1.2]
  have bottom : (f 1).im < 0 := by
    change (contour K 1).im-z.im < 0
    rw [(contour_coordinates K 1).2]
    linarith [hz.1.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals iRight iLeft]
  change (∫ x in (-1:ℝ)..0, v x/f x) + (∫ x in (0:ℝ)..1, v x/f x) = _
  rw [right,left,closed]
  apply Complex.ext
  · simp [log_re,mul_re]
  · simp [log_im,mul_im,arg_neg_eq_arg_sub_pi_of_im_pos top,arg_neg_eq_arg_add_pi_of_im_neg bottom]
    ring

/-- A pole strictly below the real axis contributes zero to this contour. -/
theorem contour_integral_below (K : ℝ) {z : ℂ} (hz : z.im<0) :
    (∫ x in (-1:ℝ)..1, cauchyKernel K z x) = 0 := by
  let f := fun x => contour K x-z
  have df (x : ℝ) : HasDerivAt f (deriv (contour K) x) x :=
    ((contour_smooth K).differentiable (by simp) x).hasDerivAt.sub_const z
  have cut (x : ℝ) (hx : x ∈ uIcc (-1:ℝ) 1) : f x ∈ slitPlane := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hx
    exact mem_slitPlane_iff.mpr (Or.inr (sub_ne_zero.mpr ((contour_height hx K).trans_lt' hz).ne'))
  have closed : f (-1) = f 1 := congrArg (· - z) (contour_closed K)
  exact (log_arc df ((contour_smooth K).continuous_deriv (by simp)) cut).trans (by rw [closed,sub_self])

end Waterdrop.Pencil
