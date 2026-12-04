module

public import Waterdrop.Algebra.RealAxis
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Smooth dependence of a rational edge integral on its real parameter. -/

@[expose] public noncomputable section
namespace Waterdrop.RealAxis
open Set MeasureTheory Polynomial
open scoped Polynomial

def edgeIntegral (V S : ℚ[X][X]) (t : ℝ) : ℝ :=
  ∫ x in (-1:ℝ)..1, evalRat V x t / evalRat S x t

private theorem smooth_read (p : ℝ[X][X]) (k : ℕ) :
    ContDiff ℝ k (fun z : ℝ × ℝ => readPoint z.2 z.1 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | monomial i a =>
    simp [readPoint]
    have h : ContDiff ℝ k a.eval := by simpa only [coe_aeval_eq_eval] using! a.contDiff_aeval (𝕜 := ℝ) k
    exact (h.comp contDiff_snd).mul (contDiff_fst.pow i)

theorem evalRat_contDiff (p : ℚ[X][X]) (k : ℕ) :
    ContDiff ℝ k (fun z : ℝ × ℝ => evalRat p z.1 z.2) :=
  (smooth_read (p.map (mapRingHom (Rat.castHom ℝ))) k).comp (contDiff_snd.prodMk contDiff_fst)

theorem edgeIntegral_contDiffOn (V S : ℚ[X][X]) (k : ℕ) {O : Set ℝ} (ho : IsOpen O)
    (regular : ∀ t ∈ O, ∀ x ∈ Icc (-1:ℝ) 1, evalRat S x t ≠ 0) :
    ContDiffOn ℝ k (edgeIntegral V S) O := by
  let f := fun t x => evalRat V x t / evalRat S x t
  have smooth : ContDiffOn ℝ k f.uncurry (O ×ˢ uIcc (-1:ℝ) 1) :=
    (smooth_read _ k).contDiffOn.div (smooth_read _ k).contDiffOn (fun z hz => regular _ hz.1 _
      (uIcc_of_le (by norm_num : (-1:ℝ)≤1) ▸ hz.2))
  exact smooth.parametric_intervalIntegral (μ := volume) ho

end Waterdrop.RealAxis
