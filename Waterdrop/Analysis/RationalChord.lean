module

public import Waterdrop.Analysis.ChordDeterminant
public import Waterdrop.Analysis.RationalEdge

/-! Rational straight-edge data, chosen freely below any prescribed spatial
scale. The same scale works for every polynomial reference of the chosen order. -/

@[expose] public noncomputable section
namespace Waterdrop.ChordKernel
open Polynomial Set RealAxis
open scoped Polynomial

/-- The denominator in the original spatial and input coordinates. -/
def chordSpeed (ξ ℓ : ℚ) : ℚ[X][X] := 1+(C (C ξ*X)-C (C ℓ)*X)^2

theorem eval_chordSpeed (ξ ℓ : ℚ) (x t : ℝ) :
    evalRat (chordSpeed ξ ℓ) x t = 1+((ξ:ℝ)*x-(ℓ:ℝ)*t)^2 := by
  simp [chordSpeed,evalRat,readPoint]

theorem chordSpeed_lower (ξ ℓ : ℚ) (x t : ℝ) : 1 ≤ evalRat (chordSpeed ξ ℓ) x t := by
  rw [eval_chordSpeed]
  linarith only [sq_nonneg ((ξ:ℝ)*x-(ℓ:ℝ)*t)]

theorem edgeIntegral_eq_readout (T : ℚ[X]) (ξ ℓ : ℚ) :
    edgeIntegral (C T) (chordSpeed ξ ℓ) = readout (T.map (Rat.castHom ℝ)).eval ξ ℓ := by
  funext t
  simp only [edgeIntegral,readout,eval_chordSpeed,kernel,div_eq_mul_inv]
  simp [evalRat,readPoint]

/-- The spatial scale precedes all real reference coefficients and accuracy
requests. Both remaining witnesses are rational and common to all inputs. -/
theorem rational_chord {b : ℕ} (hb : 0 < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ξ : ℚ, 0 < ξ ∧ (ξ:ℝ) < δ ∧ 0 < (momentMatrix b ξ).det ∧
      ∀ (P : ℝ[X]), P.degree < (b : WithBot ℕ) → ∀ ε : ℝ, 0 < ε →
      ∃ ℓ : ℚ, 0 < ℓ ∧ (ℓ:ℝ) < 1/2 ∧ ∃ T : ℚ[X], T.degree < (b : WithBot ℕ) ∧
        let E := fun t => edgeIntegral (C T) (chordSpeed ξ ℓ) t - P.eval t
        ∃ e < ε, ∀ t ∈ Icc (-1/2:ℝ) (1/2), DifferentiableAt ℝ E t ∧ max |E t| |deriv E t| ≤ e := by
  obtain ⟨ξ,hp,small,rank⟩ := common_rational_shift {b} hδ
  have hz := rank b (Finset.mem_singleton_self b)
  refine ⟨ξ,hp,small,hz,?_⟩
  intro P deg ε tol
  simpa only [edgeIntegral_eq_readout] using rational_readout_of_det_ne_zero hb ξ hz.ne' P deg tol

end Waterdrop.ChordKernel
