module

public import Waterdrop.Analysis.ConvexLevels

/-! Trapping bounded complementary components between regular energy
levels, and changing the base point of a nest within every bounded component. -/

@[expose] public noncomputable section
namespace Waterdrop
open Set Bornology PlaneCurvature ConvexLevels PlanarDynamics

theorem oneNest_change_point {X ι : Type*} [MetricSpace X] {O : ι→Set X} {c q : X}
    (nest : OneNest c O) (inside : ∀ i, q∈connectedComponentIn (O i)ᶜ c) : OneNest q O := by
  have eqn (i) := connectedComponentIn_eq (inside i)
  refine ⟨nest.1,?_,?_⟩
  · intro i
    rw [← eqn]
    exact ⟨inside i,(nest.2.1 i).2⟩
  · intro i j h
    rw [← eqn,← eqn]
    exact nest.2.2 i j h

/-- If a curve lies inside an outer disk level, a bounded component of its
complement can contain only points of the disk or its boundary level. -/
theorem ConvexLevels.DiskLevel.traps_bounded_component {Ω : Set Space} {H : Space→ℝ}
    {c : Space} {h : ℝ} (disk : DiskLevel Ω H c h) {O : Set Space} (sub : O⊆above Ω H h)
    {x : Space} (bounded : IsBounded (connectedComponentIn Oᶜ x)) :
    x∈Ω ∧ h≤H x := by
  by_cases boundary : x∈level Ω H h
  · exact ⟨boundary.1,boundary.2.ge⟩
  by_cases inside : x∈above Ω H h
  · exact ⟨inside.1,inside.2.le⟩
  exfalso
  apply inside
  apply (disk.bounded_iff x boundary).mp
  apply bounded.subset
  apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn boundary)
  intro y hy hO
  have outer : y∈connectedComponentIn (level Ω H h)ᶜ c := disk.interior_eq.symm ▸ sub hO
  have eqn := (connectedComponentIn_eq hy).trans (connectedComponentIn_eq outer).symm
  exact inside (disk.interior_eq ▸ eqn ▸ mem_connectedComponentIn boundary)

/-- Every point above the upper energy bound of the curve lies with the
reference center, by connectedness of the convex superlevel. -/
theorem ConvexLevels.DiskLevel.inner_subset_component {Ω : Set Space} {H : Space→ℝ}
    {c : Space} {h : ℝ} (disk : DiskLevel Ω H c h) (center : c∈above Ω H h)
    {O : Set Space} (low : ∀ z∈O, H z≤h) : above Ω H h⊆connectedComponentIn Oᶜ c :=
  disk.convex_above.isPreconnected.subset_connectedComponentIn center fun z hz mem => (low z mem).not_gt hz.2

end Waterdrop
