module

public import Waterdrop.Dynamics.OrbitMoments
public import Waterdrop.Dynamics.VariationWitness
public import Waterdrop.Analysis.AffineVariation

@[expose] public section

/-! Uniform C¹ control for the two actual constant perturbations on compact
regular energies, and preservation of one simple physical zero per bracket. -/

noncomputable section
namespace Waterdrop
open Set Function MvPolynomial Hilbert16Target PlanarDynamics QuarticCompanion PlaneCurvature Lens
open scoped ContDiff Topology

namespace Lens.EnergyGeometry
variable {p : Lens.Parameters} {c : Space} (g : EnergyGeometry p c) (A : Waterdrop.Family)
  (energy : A.H=p.H) (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z)

include g energy speed

theorem correction_tolerance {K : Set ℝ} (compact : IsCompact K) (inside : K⊆Ioo 0 (atPoint p.H c))
    {μ : ℝ} (mp : 0<μ) :
    ∃ δ>0, ∀ (a : ℕ) (k s t : ℚ), |(s:ℝ)|<δ → |(t:ℝ)|<δ → ∀ h∈K,
      let B := (A.powerCorrection a k).translate s t
      |orbitVariation B p c h-orbitVariation A p c h|<μ ∧
        |deriv (orbitVariation B p c) h-deriv (orbitVariation A p c) h|<μ := by
  have sm (Q : QPoly) := (g.smooth_moment A energy speed Q).of_le (show (1:WithTop ℕ∞)≤∞ by simp)
  obtain ⟨δ,dp,all⟩ := AffineVariation.uniform_C1 compact inside isOpen_Ioo (sm A.ratePoly)
    (sm (pderiv 0 A.H)) (sm (pderiv 1 A.H)) mp
  exact ⟨δ,dp,fun a k s t hs ht => all s t hs ht _ (fun _ hh => g.corrected_variation A energy speed a k s t hh)⟩

/-- Package one actual orbit per simple energy for a family on the fixed
drift. The canonical field, the whole orbit and its return time refer to
the given polynomial coefficients. -/
theorem variation_levels {ι : Type*} [Finite ι] {e : ι→ℝ} (ei : Injective e)
    (reg : ∀ i, e i∈Ioo 0 (atPoint p.H c))
    (zeros : ∀ i, orbitVariation A p c (e i)=0 ∧ deriv (orbitVariation A p c) (e i)≠0) :
    VariationLevels A p c e := by
  refine ⟨ei,reg,g.oneNest A energy e ei reg,?_,zeros,?_⟩
  · intro i
    obtain ⟨γ,flight,_⟩ := g.oval_flight A energy speed (reg i)
    dsimp only
    rwa [flight.canonical]
  · apply signedBrackets_of_simple_zeros ((g.smooth_moment A energy speed A.ratePoly).of_le (by simp)) e ei reg
    · exact fun i => (zeros i).1
    · exact fun i => (zeros i).2

/-- Pure power correction retains even the original roots. -/
theorem power_levels {ι : Type*} [Finite ι] {e : ι→ℝ} (levels : VariationLevels A p c e) (a : ℕ) (k : ℚ) :
    VariationLevels (A.powerCorrection a k) p c e := by
  apply g.variation_levels (A.powerCorrection a k) energy speed levels.injective levels.regular
  intro i
  have eq : orbitVariation (A.powerCorrection a k) p c =ᶠ[𝓝 (e i)] orbitVariation A p c :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (levels.regular i)) (fun _ hh => g.power_variation A energy speed a k hh)
  rw [eq.eq_of_nhds,eq.deriv_eq]
  exact levels.zeros i

/-- The same signed half-margin holds at every energy of every original
bracket, uniformly in the power correction. Corrected simple zeros may
move inside their individual brackets. -/
theorem corrected_brackets {ι : Type*} [Finite ι] {e : ι→ℝ}
    (B : SignedBrackets (orbitVariation A p c) 0 (atPoint p.H c) e) :
    ∃ δ>0, ∀ (a : ℕ) (k s t : ℚ), |(s:ℝ)|<δ → |(t:ℝ)|<δ →
      let F := (A.powerCorrection a k).translate s t
      (∀ i h, h∈Icc (B.left i) (B.right i) →
        |orbitVariation F p c h-orbitVariation A p c h|<B.margin/2 ∧
        |deriv (orbitVariation F p c) h-deriv (orbitVariation A p c) h|<B.margin/2) ∧
      ∃ q : ι→ℝ, (∀ i, q i∈Ioo (B.left i) (B.right i)) ∧ VariationLevels F p c q := by
  let K := ⋃ i, Icc (B.left i) (B.right i)
  have compact : IsCompact K := isCompact_iUnion fun _ => isCompact_Icc
  have sub (i) : Icc (B.left i) (B.right i)⊆Ioo 0 (atPoint p.H c) :=
    fun _ hx => ⟨(B.endpoints i).1.trans_le hx.1,hx.2.trans_lt (B.endpoints i).2.2.2⟩
  obtain ⟨δ,dp,bound⟩ := g.correction_tolerance A energy speed compact (iUnion_subset sub) (half_pos B.positive)
  refine ⟨δ,dp,?_⟩
  intro a k s t hs ht F
  have on_bracket (i h) (hh : h∈Icc (B.left i) (B.right i)) := bound a k s t hs ht h (mem_iUnion.mpr ⟨i,hh⟩)
  let near := B.perturb (g := orbitVariation F p c) (fun i h hh => (on_bracket i h hh).1)
    (fun i h hh => (on_bracket i h hh).2)
  have smooth := g.smooth_moment F energy speed F.ratePoly
  obtain ⟨q,inj,roots⟩ := near.simple_zeros fun i => smooth.continuousOn.mono (sub i)
  exact ⟨on_bracket,q,fun i => (roots i).1,g.variation_levels F energy speed inj
    (fun i => sub i (Ioo_subset_Icc_self (roots i).1)) (fun i => (roots i).2)⟩

end Lens.EnergyGeometry

/-- A nonempty signed energy bracket detects a nonzero polynomial energy
rate. The argument only uses its endpoint value on the physical flight. -/
theorem VariationLevels.rate_ne_zero {A : Family} {p : Lens.Parameters} {c : Space} {ι : Type*} [Nonempty ι]
    {e : ι→ℝ} (levels : VariationLevels A p c e) : A.ratePoly≠0 := by
  obtain ⟨B⟩ := levels.brackets
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro eq
  have zero (h : ℝ) : orbitVariation A p c h=0 := by simp [orbitVariation,eq,atPoint,toReal]
  have lo := B.left_bound i
  rw [zero,mul_zero,neg_zero] at lo
  exact B.positive.not_ge lo

end Waterdrop
