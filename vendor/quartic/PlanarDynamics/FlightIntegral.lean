module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Regularity of a parameterized path integral with parameter-dependent duration. -/

public section
namespace PlanarDynamics

open Set MeasureTheory

/-- Integrating up to a varying return time preserves joint C¹ regularity.
The common flight strip need only contain the rescaled closed time intervals. -/
theorem contDiffOn_integral_to_time {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} {Ω : Set (P × ℝ)} {τ : P → ℝ} {f : P × ℝ → ℝ} (ho : IsOpen U)
    (hτ : ContDiffOn ℝ 1 τ U) (hf : ContDiffOn ℝ 1 f Ω)
    (hstay : ∀ q ∈ U, ∀ u ∈ Icc (0 : ℝ) 1, (q, u * τ q) ∈ Ω) :
    ContDiffOn ℝ 1 (fun q => ∫ t in 0..τ q, f (q,t)) U := by
  let g := fun (q : P) (u : ℝ) => f (q, u * τ q)
  let K : Set (P × ℝ) := U ×ˢ uIcc (0 : ℝ) 1
  have hpr : MapsTo Prod.fst K U := fun _ hz => hz.1
  have hg : ContDiffOn ℝ 1 g.uncurry K :=
    hf.comp (contDiffOn_fst.prodMk (contDiffOn_snd.mul (hτ.comp contDiffOn_fst hpr)))
      (fun z hz => hstay _ hz.1 _ (by simpa only [uIcc_of_le zero_le_one] using hz.2))
  have hi := hg.parametric_intervalIntegral (μ := volume) ho
  apply (hτ.mul hi).congr
  intro q _
  have h := intervalIntegral.smul_integral_comp_mul_right (fun t => f (q,t)) (a := 0) (b := 1) (τ q)
  simpa only [zero_mul, one_mul, smul_eq_mul, g] using h.symm

end PlanarDynamics
