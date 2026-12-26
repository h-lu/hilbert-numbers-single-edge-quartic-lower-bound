module

public import Waterdrop.Dynamics.Field
public import SmoothFirstReturn

@[expose] public section

/-! From a single reference flight to a genuine first positive return and a
smooth normalized energy displacement for the waterdrop family. -/

noncomputable section
namespace Waterdrop.Family
open Set Filter Hilbert16Target PlanarDynamics QuarticCompanion
open scoped Topology ContDiff

theorem analytic_field (A : Family) :
    ContDiff ℝ ω (fun q : ℝ × Plane => fieldValue (A.field q.1) q.2) := by
  apply contDiff_pi.mpr
  intro i
  have cs (p : QPoly) : ContDiff ℝ ω (fun q : ℝ × Plane => atPoint p q.2) :=
    (AnalyticOnNhd.eval_mvPolynomial (toReal p)).contDiff.comp contDiff_snd
  simpa [fieldValue,field,atPoint] using
    (cs (A.drift i)).add (contDiff_fst.mul (cs (A.perturbation i)))

theorem smooth_field (A : Family) :
    ContDiff ℝ ∞ (fun q : ℝ × Plane => fieldValue (A.field q.1) q.2) :=
  A.analytic_field.of_le (by simp)

/-- A gradient-energy section supplies the initial label, transverse
reference solution and absence of intermediate section contacts. The hit,
its minimality, the nearby ODE paths and the displacement are conclusions. -/
theorem local_first_return (A : Family) (init : ℝ → Plane) (sectionSet : Set Plane)
    (height : Plane → ℝ) (hheight : ContDiff ℝ 1 height)
    (cut : ∀ z ∈ sectionSet, height z = 0) (h₀ T : ℝ) (γ : ℝ → Plane)
    (initial : ContDiffAt ℝ 1 init h₀)
    (ref : RegularReferenceSolution (fun ε => fieldValue (A.field ε)) init sectionSet height 0 h₀ T γ)
    (energy : ∀ᶠ h in 𝓝 h₀, atPoint A.H (init h) = h) :
    ∃ (U : Set (ℝ × ℝ)) (φ : (ℝ × ℝ) × ℝ → Plane) (τ g : ℝ × ℝ → ℝ),
      IsOpen U ∧ (0,h₀) ∈ U ∧ τ (0,h₀) = T ∧
      ContDiffOn ℝ 1 τ U ∧ ContDiffOn ℝ 1 g U ∧
      g (0,h₀) = (∫ t in 0..T, atPoint A.ratePoly (γ t)) ∧
      ∀ q ∈ U, φ (q,0) = init q.2 ∧
        IsIntegralCurveOn (fun t => φ (q,t)) (fun _ => fieldValue (A.field q.1)) (Icc 0 (τ q)) ∧
        IsFirstReturn (fun t => φ (q,t)) sectionSet (τ q) ∧
        atPoint A.H (φ (q,τ q)) = q.2 + q.1*g q := by
  obtain ⟨G,η,φ,τ,op,b₀,hη,time,hφ,hτ,_,reference,flights⟩ :=
    exists_firstReturn_of_reference_solution (fun ε : ℝ => fieldValue (A.field ε)) A.smooth_field init sectionSet height hheight cut
    0 h₀ initial T ref.positive γ ref.continuous ref.solves ref.initial ref.starts
    ref.ends ref.chart ref.normal_start ref.normal_end ref.avoids_closure
  obtain ⟨W,hW,opW,memW⟩ := mem_nhds_iff.mp energy
  let U := G ∩ Prod.snd ⁻¹' W
  let g := fun q : ℝ × ℝ => ∫ t in 0..τ q, atPoint A.ratePoly (φ (q,t))
  have stays (q : ℝ × ℝ) (hq : q ∈ G) (u : ℝ) (hu : u ∈ Icc 0 1) :
      (q,u*τ q) ∈ G ×ˢ Ioo (-η) (T+η) := by
    have f := flights q hq
    refine ⟨hq, ?_, ?_⟩
    · exact (neg_lt_zero.mpr hη).trans_le (mul_nonneg hu.1 f.2.2.2.2.positive.le)
    · exact (mul_le_of_le_one_left f.2.2.2.2.positive.le hu.2).trans_lt f.2.1
  refine ⟨U,φ,τ,g,op.inter (opW.preimage continuous_snd),⟨b₀,memW⟩,time,
    hτ.mono inter_subset_left,(A.regular_normalized_integral op hφ hτ stays).mono inter_subset_left,?_,?_⟩
  · dsimp [g]
    rw [time]
    exact intervalIntegral.integral_congr (fun t ht =>
      congrArg (atPoint A.ratePoly) (reference _ (uIcc_of_le ref.positive.le ▸ ht)))
  · intro q hq
    obtain ⟨start,_,_,ode,hit⟩ := flights q hq.1
    refine ⟨start,ode,hit,?_⟩
    have diff := A.flight_displacement hit.positive.le ode
    rw [start,hW hq.2] at diff
    change atPoint A.H (φ (q,τ q)) - q.2 = q.1*g q at diff
    linarith

end Waterdrop.Family
