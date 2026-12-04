module

public import Waterdrop.Analysis.BandCover

/-! Turning a thin-band volume bound into estimates for weighted area and
its input derivative. The derivative in energy needs only forward bands. -/

@[expose] public noncomputable section
namespace Waterdrop.BandIntegral
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def inputD (k : E×ℝ→ℝ) (q : E×ℝ) := fderiv ℝ k q (0,1)

theorem smooth_inputD {k : E×ℝ→ℝ} {q : E×ℝ} (s : ContDiffAt ℝ ω k q) :
    ContDiffAt ℝ ω (inputD k) q := (s.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const

theorem input_deriv {k : E×ℝ→ℝ} {z : E} {t : ℝ} (s : ContDiffAt ℝ ω k (z,t)) :
    HasDerivAt (fun u => k (z,u)) (inputD k (z,t)) t :=
  (s.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))

theorem uniform_norms {K : Set E} {T : Set ℝ} {k : E×ℝ→ℝ} (kc : IsCompact K) (tc : IsCompact T)
    (s : ∀ z∈K, ∀ t∈T, ContDiffAt ℝ ω k (z,t)) :
    ∃ A≥0, ∀ z∈K, ∀ t∈T, |k (z,t)|≤A ∧ |inputD k (z,t)|≤A := by
  obtain ⟨M,bound⟩ := (kc.prod tc).exists_bound_of_continuousOn
    (f := k) (fun q hq => (s _ hq.1 _ hq.2).continuousAt.continuousWithinAt)
  obtain ⟨N,dBound⟩ := (kc.prod tc).exists_bound_of_continuousOn (f := inputD k)
    (fun q hq => (smooth_inputD (s _ hq.1 _ hq.2)).continuousAt.continuousWithinAt)
  refine ⟨max |M| |N|,(abs_nonneg M).trans (le_max_left ..),fun z hz t ht => ?_⟩
  exact ⟨((bound (z,t) ⟨hz,ht⟩).trans (le_abs_self M)).trans (le_max_left ..),
    ((dBound (z,t) ⟨hz,ht⟩).trans (le_abs_self N)).trans (le_max_right ..)⟩

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ]

/-- Differentiate in the independent real input on a fixed physical
measurable subset, including the full open lens at zero energy. -/
theorem input_integral {K U : Set E} {k : E×ℝ→ℝ} (kc : IsCompact K) (hm : MeasurableSet U)
    (sub : U⊆K) (s : ∀ z∈K, ∀ t, ContDiffAt ℝ ω k (z,t)) (u : ℝ) :
    HasDerivAt (fun t => ∫ z in U, k (z,t) ∂μ) (∫ z in U, inputD k (z,u) ∂μ) u := by
  let T := Icc (u-1) (u+1)
  obtain ⟨A,_,bound⟩ := uniform_norms (T := T) kc isCompact_Icc (fun z hz t _ => s z hz t)
  have cont (t : ℝ) : ContinuousOn (fun z => k (z,t)) K := fun z hz =>
    ((s z hz t).continuousAt.comp (f := fun x : E => (x,t)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have der : ContinuousOn (fun z => inputD k (z,u)) K := fun z hz =>
    ((smooth_inputD (s z hz u)).continuousAt.comp (f := fun x : E => (x,u)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have aeU : ∀ᵐ z ∂μ.restrict U, z∈U := ae_restrict_mem hm
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr
    ((measure_mono sub).trans_lt kc.measure_lt_top).ne
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict U)
    (F := fun t z => k (z,t)) (F' := fun t z => inputD k (z,t)) (bound := fun _ => A)
    (show T∈𝓝 u from Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t => ((cont t).mono sub).aestronglyMeasurable hm)
    (((cont u).integrableOn_compact kc).mono_set sub) ((der.mono sub).aestronglyMeasurable hm)
    (aeU.mono fun z hz t ht => (bound z (sub hz) t ht).2) (integrable_const _)
    (aeU.mono fun z hz t _ => input_deriv (s z (sub hz) t))).2

theorem input_integral_C1 {K U : Set E} {k : E×ℝ→ℝ} (kc : IsCompact K) (hm : MeasurableSet U)
    (sub : U⊆K) (s : ∀ z∈K, ∀ t, ContDiffAt ℝ ω k (z,t)) :
    ContDiff ℝ 1 (fun t => ∫ z in U, k (z,t) ∂μ) := by
  have first := input_integral (μ := μ) kc hm sub s
  have second := input_integral (μ := μ) kc hm sub (fun z hz t => smooth_inputD (s z hz t))
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (first t).differentiableAt,?_⟩
  rw [show deriv (fun t => ∫ z in U, k (z,t) ∂μ)=(fun t => ∫ z in U, inputD k (z,t) ∂μ)
    from funext fun t => (first t).deriv]
  exact continuous_iff_continuousAt.mpr fun t => (second t).continuousAt

def above (Ω : Set E) (H : E→ℝ) (h : ℝ) := Ω ∩ H ⁻¹' Ioi h

omit [NormedSpace ℝ E] in
/-- Absolute change of a weighted superlevel integral is bounded by its
supremum on the finite physical band times the area of that band. -/
theorem difference {Ω K : Set E} {H k : E→ℝ} {a b A : ℝ} (ab : a≤b) (hm : MeasurableSet Ω)
    (hc : Continuous H) (sub : Ω⊆K) (kc : IsCompact K) (cont : ContinuousOn k K)
    (bound : ∀ z∈Ω, |k z|≤A) :
    |(∫ z in above Ω H a, k z ∂μ)-(∫ z in above Ω H b, k z ∂μ)|≤A*μ.real (BandCover.band Ω H a b) := by
  have diff : above Ω H a \ above Ω H b=BandCover.band Ω H a b := by
    ext z
    change (z∈Ω ∧ a<H z) ∧ ¬(z∈Ω ∧ b<H z) ↔ z∈Ω ∧ a<H z ∧ H z≤b
    simp only [not_and,not_lt]
    tauto
  rw [← setIntegral_sdiff (s := above Ω H a) (t := above Ω H b) (hm.inter (hc.measurable measurableSet_Ioi))
    ((cont.integrableOn_compact kc).mono_set (fun _ hz => sub hz.1))
    (fun _ hz => ⟨hz.1,ab.trans_lt hz.2⟩),diff]
  exact norm_setIntegral_le_of_norm_le_const (f := k) (C := A) (μ := μ) (s := BandCover.band Ω H a b) ((measure_mono (s := BandCover.band Ω H a b) (fun _ hz => sub hz.1)).trans_lt kc.measure_lt_top)
    (fun z hz => bound z hz.1)

/-- A forward Lipschitz bound controls the ordinary energy derivative when
that derivative exists, without differentiating any chart boundaries. -/
theorem slope_bound {f : ℝ→ℝ} {h d L : ℝ} (der : HasDerivAt f d h)
    (bound : ∀ᶠ b in 𝓝[>] h, |f b-f h|≤L*(b-h)) : |d|≤L := by
  have lim := (der.tendsto_slope.mono_left (nhdsWithin_mono _ (show Ioi h⊆{h}ᶜ from fun _ hx => ne_of_gt hx))).abs
  apply le_of_tendsto lim
  filter_upwards [bound,self_mem_nhdsWithin] with b hb pos
  change h<b at pos
  rw [slope_fun_def_field,abs_div,abs_of_pos (sub_pos.mpr pos)]
  exact (div_le_iff₀ (sub_pos.mpr pos)).2 hb

end Waterdrop.BandIntegral
