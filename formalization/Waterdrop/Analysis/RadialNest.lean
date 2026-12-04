module
public import Probe.AngularLift
public import PlanarDynamics.NestTransport

/-! Bounded complementary components of disjoint positive radial graphs in
one chart. This abstracts the chart argument of the pinned quartic
development's `QuarticHilbert.Oval.centered_graphs_one_nest`. -/

@[expose] public noncomputable section
namespace Waterdrop
open Set Bornology PlanarDynamics

theorem positive_real_of_same_direction {z w : ℂ} (hz : z≠0) (hi : w.im=0) (hr : 0<w.re)
    (ray : direction z=direction w) : z.im=0 ∧ 0<z.re := by
  have hw : w≠0 := by rintro rfl; exact hr.false
  have rep := norm_smul_direction z
  rw [ray, coe_direction hw, smul_smul] at rep
  have k : 0<‖z‖*‖w‖⁻¹ := mul_pos (norm_pos_iff.mpr hz) (inv_pos.mpr (norm_pos_iff.mpr hw))
  rw [← rep]
  exact ⟨by simp [hi], by simpa using mul_pos k hr⟩

theorem charted_radial_oneNest {ι X : Type*} [MetricSpace X] [ProperSpace X]
    (e : X ≃ₜ ℂ) {c : X} (hc : e c=0) {K : ι→Set X} {r : ι→C(Circle,ℝ)}
    (pos : ∀ i u, 0<r i u) (graph : ∀ i, e '' K i=radialGraph (r i))
    (apart : ∀ i j, i≠j → Disjoint (K i) (K j)) : OneNest c K := by
  have sets (i) : K i=e ⁻¹' radialGraph (r i) := by rw [← graph,e.preimage_image]
  have inside (i) : e c∈radialInterior (r i) := hc ▸ zero_mem_radialInterior (pos i)
  have component (i) : e ⁻¹' radialInterior (r i)=connectedComponentIn (K i)ᶜ c := by
    rw [sets]
    exact charted_radialInterior_eq_component e (pos i) (inside i)
  refine ⟨apart,?_,?_⟩
  · intro i
    have off : c∉K i := by
      rw [sets]
      change e c∉radialGraph _
      rw [hc,mem_radialGraph_iff (pos i),norm_zero]
      exact (pos _ _).ne
    have bounded (x : X) (hx : x∉K i) : IsBounded (connectedComponentIn (K i)ᶜ x) ↔ e x∈radialInterior (r i) := by
      rw [sets i] at hx ⊢
      exact charted_radial_bounded_component_iff e (pos i) hx
    refine ⟨mem_connectedComponentIn off,(bounded _ off).2 (inside i),?_⟩
    intro x hx
    rw [← component]
    exact bounded x hx
  · intro i j hij
    rw [← component,← component]
    apply charted_strict_nest_of_disjoint_radialGraphs e (pos i) (pos j)
    rw [← graph,← graph]
    exact Set.disjoint_image_of_injective e.injective (apart i j hij)

end Waterdrop
