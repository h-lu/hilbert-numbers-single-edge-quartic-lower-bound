module

public import PlanarDynamics.SphereComponents

/-! A common bounded complementary component and strict nesting, transported
through ambient homeomorphisms between proper metric spaces. -/

@[expose] public section
namespace PlanarDynamics

open Set Bornology

/-- Every member encloses the same point. The component containing that point
is its unique bounded complementary component, and these components form a
strict nest. Disjointness is required of the actual sets themselves. -/
def OneNest {I X : Type*} [MetricSpace X] (c : X) (K : I → Set X) : Prop :=
  (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧
  (∀ i, c ∈ connectedComponentIn (K i)ᶜ c ∧ IsBounded (connectedComponentIn (K i)ᶜ c) ∧
    ∀ p ∉ K i, IsBounded (connectedComponentIn (K i)ᶜ p) ↔ p ∈ connectedComponentIn (K i)ᶜ c) ∧
  (∀ i j, i ≠ j → connectedComponentIn (K i)ᶜ c ⊂ connectedComponentIn (K j)ᶜ c ∨
    connectedComponentIn (K j)ᶜ c ⊂ connectedComponentIn (K i)ᶜ c)

/-- An ambient coordinate change preserves every part of `OneNest`, including
boundedness. Properness turns a bounded closed set into a compact set. -/
theorem OneNest.image {I X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y]
    {c : X} {K : I → Set X} (h : OneNest c K) (e : X ≃ₜ Y) :
    OneNest (e c) (fun i => e '' K i) := by
  have comp (i : I) (p : X) (hp : p ∉ K i) : e '' connectedComponentIn (K i)ᶜ p =
      connectedComponentIn (e '' K i)ᶜ (e p) := by
    rw [e.image_connectedComponentIn (show p ∈ (K i)ᶜ from hp), e.image_compl]
  have hc (i : I) : c ∉ K i := connectedComponentIn_subset _ _ (h.2.1 i).1
  refine ⟨fun i j hne => Set.disjoint_image_of_injective e.injective (h.1 i j hne), ?_, ?_⟩
  · intro i
    rw [← comp i c (hc i)]
    refine ⟨mem_image_of_mem _ (h.2.1 i).1, (bounded_homeomorph_image_iff e).2 (h.2.1 i).2.1, ?_⟩
    intro y hy
    obtain ⟨p, rfl⟩ := e.surjective y
    have hp : p ∉ K i := fun hx => hy (mem_image_of_mem e hx)
    rw [← comp i p hp, bounded_homeomorph_image_iff, (h.2.1 i).2.2 p hp]
    exact e.injective.mem_set_image.symm
  · intro i j hne
    rw [← comp i c (hc i), ← comp j c (hc j)]
    exact (h.2.2 i j hne).imp (fun hij => e.injective.image_strictMono hij)
      (fun hji => e.injective.image_strictMono hji)

end PlanarDynamics
