module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Homeomorph.Lemmas

/-! Identify the bounded component of a sphere complement, including under a
global homeomorphism of proper metric spaces. The exterior ray argument works
in any real normed space and does not require a Jordan separation theorem. -/

@[expose] public section

namespace PlanarDynamics

open Metric Set Bornology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem component_sphere_compl_of_norm_lt {r : ℝ} {z : E} (hz : ‖z‖ < r) :
    connectedComponentIn (sphere (0 : E) r)ᶜ z = ball 0 r := by
  have hzb : z ∈ ball (0 : E) r := by simpa [mem_ball] using hz
  have hbs : ball (0 : E) r ⊆ (sphere 0 r)ᶜ := by
    intro x hx he
    exact (mem_ball.mp hx).ne (mem_sphere.mp he)
  refine Set.Subset.antisymm ?_ (isPreconnected_ball.subset_connectedComponentIn hzb hbs)
  intro x hx
  have hoff : ∀ y ∈ connectedComponentIn (sphere (0 : E) r)ᶜ z, ‖y‖ ≠ r := by
    intro y hy he
    exact connectedComponentIn_subset _ _ hy (mem_sphere_zero_iff_norm.mpr he)
  have h := isPreconnected_connectedComponentIn.gt_of_ne continuous_norm.continuousOn hoff
    ⟨z, mem_connectedComponentIn (hbs hzb), hz⟩ hx
  simpa [mem_ball] using h

theorem unbounded_component_sphere_compl_of_lt_norm {r : ℝ} (hr : 0 ≤ r) {z : E}
    (hz : r < ‖z‖) : ¬ IsBounded (connectedComponentIn (sphere (0 : E) r)ᶜ z) := by
  let ray : ℝ → E := fun t => t • z
  have hn : 0 < ‖z‖ := hr.trans_lt hz
  have hnorm (t : ℝ) (ht : 1 ≤ t) : ‖ray t‖ = t * ‖z‖ := by
    simp [ray, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht)]
  have hc : Continuous ray := continuous_id.smul continuous_const
  have hsub : ray '' Ici 1 ⊆ connectedComponentIn (sphere (0 : E) r)ᶜ z := by
    apply (isPreconnected_Ici.image ray hc.continuousOn).subset_connectedComponentIn
    · exact ⟨1, le_rfl, one_smul ℝ z⟩
    · rintro _ ⟨t, ht, rfl⟩ hm
      have he := mem_sphere_zero_iff_norm.mp hm
      rw [hnorm t ht] at he
      have hl := mul_le_mul_of_nonneg_right ht (norm_nonneg z)
      linarith
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hb.subset hsub)
  let t := max 1 ((C + 1) / ‖z‖)
  have ht : 1 ≤ t := le_max_left _ _
  have bound := hC (ray t) ⟨t, ht, rfl⟩
  rw [hnorm t ht] at bound
  have lower : C + 1 ≤ t * ‖z‖ := (div_le_iff₀ hn).mp (le_max_right _ _)
  linarith

theorem bounded_component_sphere_compl_iff {r : ℝ} (hr : 0 ≤ r) {z : E} (hz : ‖z‖ ≠ r) :
    IsBounded (connectedComponentIn (sphere (0 : E) r)ᶜ z) ↔ ‖z‖ < r := by
  rcases lt_or_gt_of_ne hz with hin | hout
  · rw [component_sphere_compl_of_norm_lt hin]
    exact ⟨fun _ => hin, fun _ => isBounded_ball⟩
  · exact ⟨fun hb => False.elim ((unbounded_component_sphere_compl_of_lt_norm hr hout) hb),
      fun hin => (hin.asymm hout).elim⟩

/-- In proper metric spaces a homeomorphism preserves boundedness, by compact
closure on both sides. No metric Lipschitz estimate for the homeomorphism is needed. -/
theorem bounded_homeomorph_image_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [ProperSpace X] [ProperSpace Y] (e : X ≃ₜ Y) {s : Set X} :
    IsBounded (e '' s) ↔ IsBounded s := by
  constructor
  · intro h
    have h' := (h.isCompact_closure.image e.symm.continuous).isBounded
    exact h'.subset (fun x hx =>
      ⟨e x, subset_closure (mem_image_of_mem e hx), e.symm_apply_apply x⟩)
  · intro h
    exact (h.isCompact_closure.image e.continuous).isBounded.subset (image_mono subset_closure)

variable {X : Type*} [MetricSpace X]

theorem component_preimage_sphere_compl_of_norm_lt (e : X ≃ₜ E) {r : ℝ} {p : X}
    (hp : ‖e p‖ < r) :
    connectedComponentIn (e ⁻¹' sphere (0 : E) r)ᶜ p = e ⁻¹' ball 0 r := by
  have hoff : p ∈ (e ⁻¹' sphere (0 : E) r)ᶜ :=
    fun h => hp.ne (mem_sphere_zero_iff_norm.mp h)
  have h := e.image_connectedComponentIn hoff
  rw [← preimage_compl, e.image_preimage, component_sphere_compl_of_norm_lt hp] at h
  rw [← h, e.preimage_image, preimage_compl]

theorem bounded_component_preimage_sphere_compl_iff [ProperSpace X] [ProperSpace E]
    (e : X ≃ₜ E) {r : ℝ} (hr : 0 ≤ r) {p : X} (hp : p ∉ e ⁻¹' sphere (0 : E) r) :
    IsBounded (connectedComponentIn (e ⁻¹' sphere (0 : E) r)ᶜ p) ↔ p ∈ e ⁻¹' ball 0 r := by
  rw [← bounded_homeomorph_image_iff e,
    e.image_connectedComponentIn (show p ∈ (e ⁻¹' sphere (0 : E) r)ᶜ from hp)]
  rw [← preimage_compl, e.image_preimage, bounded_component_sphere_compl_iff hr]
  · simp [mem_ball]
  · exact fun h => hp (mem_sphere_zero_iff_norm.mpr h)
end PlanarDynamics
