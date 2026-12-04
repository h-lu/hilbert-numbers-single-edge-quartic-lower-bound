module

public import Waterdrop.Analysis.ProductBand

/-! Volume distortion in a coordinate chart and a finite cover estimate
for thin bands approaching a compact zero level. -/

@[expose] public noncomputable section
namespace Waterdrop.BandCover
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff

/-- A smooth inverse chart expands outer volume by a bounded factor on a
neighborhood of the given point. The estimate applies to arbitrary subsets. -/
theorem inverse_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (e : OpenPartialHomeomorph E E) {x : E} (src : x∈e.source)
    (smooth : ContDiffAt ℝ 1 (e.symm : E→E) (e x)) {B : Set E} (near : B∈𝓝 (e x)) :
    ∃ (V : Set E) (M : ℝ≥0), IsOpen V ∧ x∈V ∧
      (∀ z∈V, e z∈B) ∧ ∀ (s : Set E) (U : Set E), s⊆V → MapsTo e s U →
        volume s≤(M:ℝ≥0∞)*volume U := by
  let D := fderiv ℝ e.symm (e x)
  let m : ℝ≥0 := ‖D.det‖₊+1
  have big : ENNReal.ofReal |D.det|<(m:ℝ≥0∞) := by
    rw [← Real.norm_eq_abs,show ‖D.det‖=(‖D.det‖₊:ℝ) from rfl,ENNReal.ofReal_coe_nnreal]
    exact_mod_cast (lt_add_one ‖D.det‖₊)
  obtain ⟨δ,dist,pos⟩ := ((addHaar_image_le_mul_of_det_lt volume D big).and self_mem_nhdsWithin).exists
  obtain ⟨W,hW,approx⟩ := (smooth.hasStrictFDerivAt_fderiv one_ne_zero).approximates_deriv_on_nhds (Or.inr pos)
  obtain ⟨G,sub,op,mem⟩ := mem_nhds_iff.mp (inter_mem hW near)
  refine ⟨e.source ∩ e ⁻¹' G,m,e.isOpen_inter_preimage op,⟨src,mem⟩,fun _ hz => (sub hz.2).2,?_⟩
  intro s U hs maps
  have eq : e.symm '' (e '' s)=s := by
    rw [image_image]
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      simpa only [e.left_inv (hs hw).1] using hw
    · intro hz
      exact ⟨z,hz,e.left_inv (hs hz).1⟩
  calc
    volume s = volume (e.symm '' (e '' s)) := congrArg _ eq.symm
    _ ≤ (m:ℝ≥0∞)*volume (e '' s) := dist _ _ (approx.mono_set (by
      rintro _ ⟨z,hz,rfl⟩
      exact (sub (hs hz).2).1))
    _ ≤ _ := by gcongr; exact maps.image_subset

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}

def band (Ω : Set E) (H : E→ℝ) (a b : ℝ) := Ω ∩ H ⁻¹' Ioc a b

def LocalBound (μ : Measure E) (Ω : Set E) (H : E→ℝ) (V : Set E) (M : ℝ≥0) : Prop :=
  ∀ a b : ℝ, 0≤a → a<b → b≤1 →
    μ (band Ω H a b ∩ V)≤(M:ℝ≥0∞)*ENNReal.ofReal (ProductBand.modulus a b)

/-- A compact zero-level cover controls an entire thin energy collar.
The same finite sum of chart constants works for every pair of endpoints. -/
theorem finite_cover {Ω K : Set E} {H : E→ℝ} (inside : Ω⊆K) (compact : IsCompact K)
    (hc : Continuous H)
    (charts : ∀ x∈K, H x=0 → ∃ (V : Set E) (M : ℝ≥0), IsOpen V ∧ x∈V ∧ LocalBound μ Ω H V M) :
    ∃ δ>0, ∃ M : ℝ≥0, ∀ a b : ℝ, 0≤a → a<b → b≤δ →
      μ (band Ω H a b)≤(M:ℝ≥0∞)*ENNReal.ofReal (ProductBand.modulus a b) := by
  classical
  let Z := {x∈K | H x=0}
  have cz : IsCompact Z := compact.inter_right (isClosed_eq hc continuous_const)
  choose V M op mem bound using (fun z : Z => charts z z.property.1 z.property.2)
  obtain ⟨I,cover⟩ := cz.elim_finite_subcover V op (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem _⟩)
  let U := ⋃ z∈I, V z
  have ou : IsOpen U := isOpen_iUnion fun i => isOpen_iUnion fun _ => op i
  have collar : ∃ δ>0, δ≤1 ∧ ∀ z∈K, |H z|≤δ → z∈U := by
    by_cases empty : (K \ U).Nonempty
    · obtain ⟨x,hx,low⟩ := (compact.diff ou).exists_isMinOn empty hc.abs.continuousOn
      have nz : H x≠0 := fun eq => hx.2 (cover ⟨hx.1,eq⟩)
      refine ⟨min 1 (|H x|/2),lt_min zero_lt_one (half_pos (abs_pos.mpr nz)),min_le_left ..,?_⟩
      intro z hz hsmall
      by_contra out
      have le : |H x|≤|H z| := low (show z∈K \ U from ⟨hz,out⟩)
      linarith [min_le_right (1:ℝ) (|H x|/2),abs_pos.mpr nz]
    · exact ⟨1,zero_lt_one,le_rfl,fun z hz _ => by
        by_contra out
        exact empty ⟨z,hz,out⟩⟩
  obtain ⟨δ,pos,one,all⟩ := collar
  refine ⟨δ,pos,∑ i∈I, M i,?_⟩
  intro a b ha hab hb
  let B := band Ω H a b
  have sub : B⊆⋃ i∈I, B∩V i := by
    intro z hz
    have hzU := all z (inside hz.1) (show |H z|≤δ by
      rw [abs_of_nonneg (ha.trans hz.2.1.le)]
      exact hz.2.2.trans hb)
    obtain ⟨i,hi,hv⟩ := mem_iUnion₂.mp hzU
    exact mem_iUnion₂.mpr ⟨i,hi,hz,hv⟩
  calc
    μ B ≤ ∑ i∈I, μ (B∩V i) := (measure_mono sub).trans (measure_biUnion_finset_le ..)
    _ ≤ ∑ i∈I, (M i:ℝ≥0∞)*ENNReal.ofReal (ProductBand.modulus a b) :=
      Finset.sum_le_sum fun i _ => bound i a b ha hab (hb.trans one)
    _ = _ := by rw [← Finset.sum_mul]; norm_cast

end Waterdrop.BandCover
