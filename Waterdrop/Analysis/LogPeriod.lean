module

public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The logarithmic derivative along a nonvanishing closed complex path.
Its real part integrates to zero by the single-valued primitive log |f|. -/

@[expose] public noncomputable section
namespace Waterdrop.LogPeriod
open Complex MeasureTheory Set

theorem hasDerivAt_log_modulus {f : ℝ → ℂ} {v : ℂ} {x : ℝ}
    (hf : HasDerivAt f v x) (hn : f x ≠ 0) :
    HasDerivAt (fun t => Real.log (normSq (f t)) / 2) (v / f x).re x := by
  have hRe : HasDerivAt (fun t => (f t).re) v.re x := reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hIm : HasDerivAt (fun t => (f t).im) v.im x := imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hsq := (hRe.mul hRe).add (hIm.mul hIm)
  have nz := (normSq_pos.mpr hn).ne'
  rw [normSq_apply] at nz
  have h := (hsq.log nz).div_const 2
  simp only [normSq_apply,div_re] at *
  convert h using 1
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

/-- The real part of the actual complex interval integral of f'/f is zero
for a closed path avoiding zero. -/
theorem closed_logDerivative {f v : ℝ → ℂ} {a b : ℝ} (closed : f a = f b)
    (df : ∀ x ∈ uIcc a b, HasDerivAt f (v x) x) (cv : ContinuousOn v (uIcc a b))
    (away : ∀ x ∈ uIcc a b, f x ≠ 0) :
    (∫ x in a..b, v x / f x).re = 0 := by
  have cf : ContinuousOn f (uIcc a b) := fun x hx => (df x hx).continuousAt.continuousWithinAt
  have cq := cv.div cf away
  have cr : ContinuousOn (fun x => (v x / f x).re) (uIcc a b) := continuous_re.comp_continuousOn cq
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hasDerivAt_log_modulus (df x hx) (away x hx)) cr.intervalIntegrable
  have vreal := reCLM.intervalIntegral_comp_comm (μ := volume) cq.intervalIntegrable
  change (∫ x in a..b, (v x / f x).re) = (∫ x in a..b, v x / f x).re at vreal
  rw [← vreal,ft,closed,sub_self]

/-- For any polynomial avoiding zero on a closed C¹ contour, the imaginary
period of i times a real constant times its logarithmic derivative vanishes. -/
theorem polynomial_correction (p : Polynomial ℂ) (w : ℝ → ℂ) {a b : ℝ} (r : ℝ)
    (smooth : ContDiff ℝ 1 w) (closed : w a = w b)
    (away : ∀ x ∈ uIcc a b, p.eval (w x) ≠ 0) :
    (∫ x in a..b, I*(r:ℂ)*(p.derivative.eval (w x)/p.eval (w x))*deriv w x).im = 0 := by
  let f := fun x => p.eval (w x)
  let v := fun x => p.derivative.eval (w x) * deriv w x
  have df (x : ℝ) : HasDerivAt f (v x) x :=
    (p.hasDerivAt (w x)).comp x ((smooth.differentiable (by simp)).differentiableAt.hasDerivAt)
  have vc : Continuous v := (p.derivative.continuous.comp smooth.continuous).mul (smooth.continuous_deriv (by simp))
  have h := closed_logDerivative (congrArg p.eval closed) (fun x _ => df x) vc.continuousOn away
  have reorder (x : ℝ) : I*(r:ℂ)*(p.derivative.eval (w x)/p.eval (w x))*deriv w x =
      (I*(r:ℂ))*(v x/f x) := by dsimp [v,f]; ring
  simp_rw [reorder]
  rw [intervalIntegral.integral_const_mul]
  simp [mul_im,mul_re,h]

end Waterdrop.LogPeriod
