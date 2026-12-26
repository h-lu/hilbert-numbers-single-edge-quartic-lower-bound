module

public import Waterdrop.Dynamics.EnergySection
public import Waterdrop.Dynamics.FirstFlight

@[expose] public section

/-! The polar solution on a short energy-coordinate section, with the
endpoint chart used by the compact-reference first-return theorem. -/

noncomputable section
namespace Waterdrop.Lens
open Set Filter Function Hilbert16Target PlaneCurvature PolarBoundary QuarticCompanion
open scoped Topology ContDiff

/-- The canonical ODE solution through the labeled point of the energy section. -/
def sectionFlow {p : Parameters} {c : Space} (A : Waterdrop.Family) (W : EnergyWindow (atPoint p.H c)) (s : ℝ) :=
  solutionValue (fieldValue (A.field 0)) (sectionPoint W s)

/-- On an open energy window, the reference paths are genuine full-time periodic
solutions. Each one computes its own observables and meets the short transverse
section first at the physical one-turn time. -/
theorem EnergyGeometry.signed_flight {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (A : Waterdrop.Family) (eq : A.H=p.H)
    (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z)
    (W : EnergyWindow (atPoint p.H c)) {s : ℝ} (hs : s∈W.labels) :
    let h := W.middle+s
    let O := energyOval A (bottomGraph p.m p.d p.α p.θ) h
    let T := turnTime A p c h
    let cut := (g.signedSection W).image
    let γ := sectionFlow A W s
    SectionOrbit (A.field 0) O cut (sectionPoint W s) T γ ∧
      RegularReferenceSolution (fun ε => fieldValue (A.field ε)) (sectionPoint W) cut (sectionHeight c) 0 s T γ ∧
      ∀ b : Space→ℝ, ContinuousOn b O →
        (∫ t in 0..T, b (γ t))=∫ t in 0..2*Real.pi, b (levelPath p c h t)/turnSpeed A p c h t := by
  intro h O T cut actual
  obtain ⟨γ,ray,integrals⟩ := g.oval_flight A eq speed (W.regular hs)
  have mem (u : ℝ) (hu : u∈W.labels) : sectionPoint W u∈cut := ⟨u,hu,rfl⟩
  have flight : SectionOrbit (A.field 0) O cut (sectionPoint W s) T γ :=
    ray.restrict (fun z hz => ((g.section_image W z).1 hz).2.1) (mem s hs)
  rw [show actual=γ from flight.canonical]
  refine ⟨flight,?_,integrals⟩
  have normal := (g.section_normal A eq speed (W.regular hs)).ne'
  refine ⟨flight.first.positive,(continuous_iff_continuousAt.mpr fun t => (flight.solves t).continuousAt).continuousOn,
    fun t _ => flight.solves t,flight.initial,Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) mem,
    flight.closes.symm ▸ mem s hs,?_,flight.initial.symm ▸ normal,flight.closes.symm ▸ normal,flight.avoids_closure⟩
  rw [flight.closes]
  obtain ⟨lens,rayAt,energy⟩ := (g.section_image W _).1 (mem s hs)
  filter_upwards [g.open_lens.mem_nhds lens,(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds rayAt.2,
    ((isOpen_Ioo.preimage ((smooth_atPoint p.H).continuous.sub continuous_const)).mem_nhds energy)] with z hz hx he
  intro height
  exact (g.section_image W z).2 ⟨hz,⟨sub_eq_zero.mp height,hx⟩,he⟩

/-- The signed return of the unperturbed field is the identity in the
energy coordinate. Its C¹ time is the same physical period as on the full ray. -/
theorem EnergyGeometry.unperturbed_signed_return {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (A : Waterdrop.Family) (eq : A.H=p.H)
    (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z)
    (W : EnergyWindow (atPoint p.H c)) :
    let S := g.signedSection W
    let T := fun s => turnTime A p c (W.middle+s)
    let γ := sectionFlow A W
    IsSignedReturn (A.field 0) S W.labels γ T ∧
      ∀ s∈W.labels, S.coordinate (γ s (T s))=s ∧
        SectionOrbit (A.field 0) (energyOval A (bottomGraph p.m p.d p.α p.θ) (W.middle+s))
          S.image (sectionPoint W s) (T s) (γ s) ∧
        RegularReferenceSolution (fun ε => fieldValue (A.field ε)) (sectionPoint W) S.image (sectionHeight c) 0 s (T s) (γ s) ∧
        ∀ b : Space→ℝ, ContinuousOn b (energyOval A (bottomGraph p.m p.d p.α p.θ) (W.middle+s)) →
          (∫ t in 0..T s, b (γ s t))=∫ t in 0..2*Real.pi, b (levelPath p c (W.middle+s) t)/turnSpeed A p c (W.middle+s) t := by
  intro S T γ
  have flight (s : ℝ) (hs : s∈W.labels) : SectionOrbit (A.field 0)
      (energyOval A (bottomGraph p.m p.d p.α p.θ) (W.middle+s)) S.image (sectionPoint W s) (T s) (γ s) :=
    (g.signed_flight A eq speed W hs).1
  refine ⟨?_,?_⟩
  swap
  · intro s hs
    refine ⟨(congrArg S.coordinate (flight s hs).closes).trans (S.left_inverse s hs),flight s hs,?_⟩
    exact (g.signed_flight A eq speed W hs).2
  refine ⟨isOpen_Ioo,Subset.rfl,?_,?_,?_,fun s hs => (flight s hs).first,fun s hs => (flight s hs).initial,
    fun s hs t _ => ((flight s hs).solves t).hasDerivWithinAt⟩
  · intro s hs
    exact (g.section_transversality A eq W hs).trans_ne (neg_ne_zero.mpr (speed _ (g.on_level (W.regular hs) 0).1).ne')
  · exact ((g.smooth_turnTime A eq speed).of_le (by simp)).comp
      (contDiff_const.add contDiff_id).contDiffOn (fun _ hs => W.regular hs)
  · exact (show ContDiffOn ℝ 1 (sectionPoint W) W.labels from fun s hs =>
      ((g.analytic_sectionPoint W hs).of_le (by simp)).contDiffWithinAt).congr (fun s hs => (flight s hs).closes)

end Waterdrop.Lens
