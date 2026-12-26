module

public import Waterdrop.Analysis.ReferenceIntegral
public import Waterdrop.Pencil.BottomEdge

/-! Specialization of the pole-free reference differential to the same
pencil and the same logarithmic correction as the contour period. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Complex ResidueWeights
open scoped Polynomial

def axisReference (n s L b : ℕ) (η γ τ c : ℝ) (R G : ℂ[X]) (t w : ℂ) : ℂ :=
  StableReference.form (lift (fixedDivisor n L τ)) (nodePolynomial n τ) (fixedPoly n s η γ τ)
    G R L b (I*(c:ℂ)) t w

theorem WindowRoots.reference_analytic {n s : ℕ} {η γ τ U : ℝ} {K : ℚ} (roots : WindowRoots n s η γ τ U K)
    (L b : ℕ) (c : ℝ) (R G : ℂ[X]) (t : ℂ) {w : ℂ} (hw : 0≤w.im) :
    AnalyticAt ℂ (axisReference n s L b η γ τ c R G t) w :=
  StableReference.form_analyticAt _ _ _ _ _ _ _ _ _ (fun h => hw.not_gt (roots.fixed_below w h))

/-- Imaginary integral of the reference on [-M,M], with no exclusions at
fixed real nodes. One real polynomial works for every real input t. -/
theorem WindowRoots.reference_polynomial {n s : ℕ} {η γ τ U : ℝ} {K : ℚ} (roots : WindowRoots n s η γ τ U K)
    {L b : ℕ} (hb : L+1 ≤ b) (c : ℝ) (R G : ℂ[X]) (M : ℕ) :
    ∃ Cₘ : ℝ[X], Cₘ.degree < (b : WithBot ℕ) ∧ ∀ t : ℝ,
      Cₘ.eval t = (∫ x in -(M:ℝ)..(M:ℝ), axisReference n s L b η γ τ c R G (t:ℂ) (x:ℂ)).im :=
  StableReference.interval_polynomial _ _ _ _ _ hb _ _ _
    (fun x h => (lt_irrefl (0:ℝ)) (roots.fixed_below x h))

/-- The geometric and logarithmic tails (C.1), specialized to the actual
pencil with its spatial derivative and its Hermite jet. -/
theorem axisReference_difference {n s L b : ℕ} {η γ τ : ℝ} (hb : L+1 ≤ b)
    (R G : ℂ[X]) (c t : ℝ) (w : ℂ) :
    let B := lift (fixedDivisor n L τ)
    let A := nodePolynomial n τ
    let F := fixedPoly n s η γ τ
    let p := pencilAt n s η γ τ t
    let j := (HermiteJet.jet B A G R L).eval (C (t:ℂ))
    B ∣ F*G-1 → B.eval w ≠ 0 → F.eval w ≠ 0 → p.eval w ≠ 0 →
    (R.eval w/(B.eval w*p.eval w) - j.eval w/B.eval w +
      I*((c*t^(L-1):ℝ):ℂ)*(p.derivative.eval w/p.eval w)) - axisReference n s L b η γ τ c R G t w =
      (t:ℂ)^b*R.eval w*A.eval w^b/(B.eval w*F.eval w^b*p.eval w) +
      I*((c*t^(L-1):ℝ):ℂ)*((t:ℂ)*(A.eval w*F.derivative.eval w-A.derivative.eval w*F.eval w)/(F.eval w*p.eval w)) := by
  dsimp only
  rw [pencilAt_eq_linear]
  simp only [eval_sub,eval_mul,eval_C,derivative_sub,derivative_C_mul,ofReal_mul,ofReal_pow]
  intro inv bw fw pw
  have mon : (lift (fixedDivisor n L τ)).Monic := ((nodal_monic.pow L).mul nodal_monic).map _
  simpa only [axisReference,mul_assoc] using StableReference.difference R hb (I*(c:ℂ)) (t:ℂ) w mon inv
    (fixedDivisor_dvd_power ..) bw fw pw

end Waterdrop.Pencil
