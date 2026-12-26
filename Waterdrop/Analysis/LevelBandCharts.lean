module

public import Waterdrop.Analysis.BandCover

/-! Uniform outer-area bounds in regular level coordinates and in positive
product coordinates, with the target square chosen around the origin. -/

@[expose] public noncomputable section
namespace Waterdrop.BandCover
open Set Filter MeasureTheory
open scoped NNReal ENNReal ContDiff Topology

private def box : Set (Fin 2→ℝ) := {z | z 0∈Ioo (-1:ℝ) 1 ∧ z 1∈Ioo (-1:ℝ) 1}

private theorem chart_bound {Ω : Set (Fin 2→ℝ)} {H : (Fin 2→ℝ)→ℝ} {x : Fin 2→ℝ}
    (e : OpenPartialHomeomorph (Fin 2→ℝ) (Fin 2→ℝ)) (src : x∈e.source) (center : e x=0)
    (smooth : ContDiffAt ℝ 1 (e.symm : _→_) 0)
    (model : ℝ→ℝ→Set (ℝ×ℝ)) (C : ℝ≥0)
    (hit : ∀ z∈Ω, e z∈box → ∀ a b, H z∈Ioc a b → (e z 0,e z 1)∈model a b)
    (estimate : ∀ a b : ℝ, 0≤a → a<b → b≤1 →
      volume (model a b)≤(C:ℝ≥0∞)*ENNReal.ofReal (ProductBand.modulus a b)) :
    ∃ (V : Set (Fin 2→ℝ)) (M : ℝ≥0), IsOpen V ∧ x∈V ∧ LocalBound volume Ω H V M := by
  have op : IsOpen box := (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  have mem : e x∈box := by rw [center]; norm_num [box]
  obtain ⟨V,M,o,m,inside,bound⟩ := inverse_volume e src (center.symm ▸ smooth) (op.mem_nhds mem)
  refine ⟨V,M*C,o,m,?_⟩
  intro a b ha hab hb
  let F : (Fin 2→ℝ) ≃ᵐ (ℝ×ℝ) := MeasurableEquiv.finTwoArrow
  have pulled := bound (band Ω H a b ∩ V) (F ⁻¹' model a b) inter_subset_right
    (fun z hz => hit z hz.1.1 (inside z hz.2) a b hz.1.2)
  rw [(volume_preserving_finTwoArrow ℝ).measure_preimage_equiv] at pulled
  calc
    _ ≤ (M:ℝ≥0∞)*volume (model a b) := pulled
    _ ≤ (M:ℝ≥0∞)*((C:ℝ≥0∞)*ENNReal.ofReal (ProductBand.modulus a b)) := by
      gcongr
      exact estimate a b ha hab hb
    _ = _ := by simp [mul_assoc]

theorem product_chart {Ω : Set (Fin 2→ℝ)} {H : (Fin 2→ℝ)→ℝ} {x : Fin 2→ℝ}
    (e : OpenPartialHomeomorph (Fin 2→ℝ) (Fin 2→ℝ)) (src : x∈e.source) (center : e x=0)
    (smooth : ContDiffAt ℝ 1 (e.symm : _→_) 0)
    (product : ∀ z∈Ω, 0≤e z 0 ∧ 0≤e z 1 ∧ H z=e z 0*e z 1) :
    ∃ (V : Set (Fin 2→ℝ)) (M : ℝ≥0), IsOpen V ∧ x∈V ∧ LocalBound volume Ω H V M := by
  apply chart_bound e src center smooth ProductBand.band 1
  · intro z hz box a b hh
    obtain ⟨u,v,eq⟩ := product z hz
    exact ⟨⟨u,box.1.2.le⟩,⟨v,box.2.2.le⟩,eq ▸ hh⟩
  · intro a b ha hab hb
    simpa using ProductBand.volume_le ha hab hb

theorem regular_chart {Ω : Set (Fin 2→ℝ)} {H : (Fin 2→ℝ)→ℝ} {x : Fin 2→ℝ}
    (e : OpenPartialHomeomorph (Fin 2→ℝ) (Fin 2→ℝ)) (src : x∈e.source) (center : e x=0)
    (smooth : ContDiffAt ℝ 1 (e.symm : _→_) 0) (coord : ∀ z∈Ω, H z=e z 0) :
    ∃ (V : Set (Fin 2→ℝ)) (M : ℝ≥0), IsOpen V ∧ x∈V ∧ LocalBound volume Ω H V M := by
  apply chart_bound e src center smooth (fun a b => Ioc a b ×ˢ Icc (-1:ℝ) 1) 2
  · intro z hz box a b hh
    exact ⟨coord z hz ▸ hh,Ioo_subset_Icc_self box.2⟩
  · intro a b _ hab _
    change volume.prod volume _≤_
    rw [Measure.prod_prod,Real.volume_Ioc,Real.volume_Icc]
    norm_num
    rw [mul_comm]
    gcongr
    unfold ProductBand.modulus
    nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (abs_nonneg (Real.log (if a=0 then b else a)))]

end Waterdrop.BandCover
