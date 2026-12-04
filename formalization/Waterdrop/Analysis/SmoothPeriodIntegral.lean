module

public import Waterdrop.Analysis.CompactBranch
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Local smoothness of integrals over a fixed compact turn, and of the
tangent in the integration variable. No control at a limiting level is needed. -/

@[expose] public noncomputable section
namespace Waterdrop.SmoothPeriodIntegral
open Set Filter
open scoped ContDiff Topology

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem analytic_tangent {f : P×ℝ→E} {q : P×ℝ} (s : ContDiffAt ℝ ω f q) :
    ContDiffAt ℝ ω (fun x : P×ℝ => deriv (fun t => f (x.1,t)) x.2) q := by
  have d : ContDiffAt ℝ ω (fun x => fderiv ℝ f x (0,1)) q :=
    (s.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const
  exact d.congr_of_eventuallyEq ((s.eventually (by simp)).mono (fun _ hs =>
    CompactBranch.deriv_slice (hs.differentiableAt (by simp))))

theorem smooth_integral {a b : ℝ} {p : P} {f : P→ℝ→ℝ}
    (s : ∀ t∈uIcc a b, ContDiffAt ℝ ω (Function.uncurry f) (p,t)) :
    ContDiffAt ℝ ∞ (fun x => ∫ t in a..b, f x t) p := by
  have near : ∀ᶠ x in 𝓝 p, ∀ t∈uIcc a b, ContDiffAt ℝ ω (Function.uncurry f) (x,t) :=
    isCompact_uIcc.eventually_forall_of_forall_eventually (fun t ht => (s t ht).eventually (by simp))
  obtain ⟨U,good,op,mem⟩ := mem_nhds_iff.mp near
  apply ContDiffOn.contDiffAt (s := U) _ (op.mem_nhds mem)
  apply ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume) (f := f) op
  exact fun q hq => ((good hq.1 _ hq.2).of_le (by simp)).contDiffWithinAt

end Waterdrop.SmoothPeriodIntegral
