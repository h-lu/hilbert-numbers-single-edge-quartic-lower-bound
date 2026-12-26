module

public import Waterdrop.Analysis.CompactBranch
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniform decay of integrals with a large spatial weight. The gap may
vanish at the endpoints. Its positivity in the interior suffices for
convergence of the integral and its ordinary parameter derivative. -/

@[expose] public noncomputable section
namespace Waterdrop.WeightedEdge
open Set Filter MeasureTheory
open scoped Topology

/-- A single integrable majorant loses all its mass in the limit, even when
neither endpoint has a positive gap. -/
theorem majorant_limit {l r s C : ℝ} (lr : l ≤ r) (hs : 0 < s) (hC : 0 ≤ C)
    (w : ℝ → ℝ) (hw : Continuous w) (hn : ∀ x ∈ Icc l r, 0 ≤ w x)
    (hp : ∀ x ∈ Ioo l r, 0 < w x) :
    Tendsto (fun n : ℕ => ∫ x in l..r, C/(s+n*w x)) atTop (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := l) (b := r) (l := atTop (α := ℕ))
    (F := fun n x => C/(s+n*w x)) (f := fun _ => (0:ℝ)) (fun _ => C/s)
    (Eventually.of_forall fun n => (measurable_const.div
      (measurable_const.add (measurable_const.mul hw.measurable))).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun x hx => by
      have hx' := Ioc_subset_Icc_self ((uIoc_of_le lr) ▸ hx)
      have lower : s ≤ s+(n:ℝ)*w x := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hn x hx'))
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hC (hs.le.trans lower))]
      exact div_le_div_of_nonneg_left hC hs lower)
    (intervalIntegrable_const (c := C/s)) (by
      filter_upwards [volume.ae_ne r] with x hx hi
      have inside : x ∈ Ioc l r := uIoc_of_le lr ▸ hi
      exact tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (hp x ⟨inside.1,lt_of_le_of_ne inside.2 hx⟩))))
  simpa only [intervalIntegral.integral_zero] using h

private theorem integral_bound {l r : ℝ} (lr : l ≤ r) {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc l r)) (h : ∀ x ∈ Icc l r, |f x| ≤ g x) :
    |∫ x in l..r, f x| ≤ ∫ x in l..r, g x := by
  rw [← Real.norm_eq_abs,intervalIntegral.integral_of_le lr,intervalIntegral.integral_of_le lr]
  exact MeasureTheory.norm_integral_le_of_norm_le ((hg.intervalIntegrable_of_Icc lr).1)
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => (Real.norm_eq_abs _).trans_le (h x (Ioc_subset_Icc_self hx)))

/-- A common error tending to zero on a compact parameter set. The numerator
and base denominator are jointly C¹. Only the spatial gap is multiplied by n.
No uniform lower bound on that gap is required. -/
theorem integral_C1_limit {l r : ℝ} (lr : l ≤ r) {T : Set ℝ} (hT : IsCompact T)
    (A B : ℝ × ℝ → ℝ) (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (pos : ∀ x ∈ Icc l r, ∀ t ∈ T, 0 < B (x,t))
    (w : ℝ → ℝ) (hw : Continuous w) (hn : ∀ x ∈ Icc l r, 0 ≤ w x)
    (hp : ∀ x ∈ Ioo l r, 0 < w x) :
    let g := fun (n : ℕ) (t : ℝ) => ∫ x in l..r, A (x,t)/(B (x,t)+n*w x)
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n t, t ∈ T →
      DifferentiableAt ℝ (g n) t ∧ max |g n t| |deriv (g n) t| ≤ e n := by
  let a := fun z : ℝ × ℝ => deriv (fun t => A (z.1,t)) z.2
  let b := fun z : ℝ × ℝ => deriv (fun t => B (z.1,t)) z.2
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun _ =>
    CompactBranch.continuousAt_input_deriv hA.contDiffAt
  have hb : Continuous b := continuous_iff_continuousAt.mpr fun _ =>
    CompactBranch.continuousAt_input_deriv hB.contDiffAt
  let H := fun z => |A z| + |a z| + |b z|
  have hH : Continuous H := (hA.continuous.abs.add ha.abs).add hb.abs
  have compact : IsCompact ((Icc l r) ×ˢ T) := isCompact_Icc.prod hT
  obtain ⟨s₀,s₀p,lower⟩ := compact.exists_forall_le' hB.continuous.continuousOn
    (fun z hz => pos _ hz.1 _ hz.2)
  obtain ⟨C₀,upper⟩ := compact.bddAbove_image hH.continuousOn
  let s := s₀/2
  let C := |C₀|+1
  have sp : 0 < s := half_pos s₀p
  have Cp : 0 < C := by dsimp [C]; positivity
  obtain ⟨V,U,_,ho,hV,hU,good⟩ := generalized_tube_lemma (s := Icc l r) isCompact_Icc hT
    ((isOpen_lt continuous_const hB.continuous).inter (isOpen_lt hH continuous_const) :
      IsOpen ({z | s < B z} ∩ {z | H z < C})) (by
        intro z hz
        exact ⟨(half_lt_self s₀p).trans_le (lower z hz),(upper (mem_image_of_mem H hz)).trans_lt
          ((le_abs_self C₀).trans_lt (lt_add_one _))⟩)
  let K := C+(C/s)*C
  have Kp : 0 ≤ K := by dsimp [K]; positivity
  let q := fun (n : ℕ) (x : ℝ) => K/(s+n*w x)
  let F := fun (n : ℕ) (t x : ℝ) => A (x,t)/(B (x,t)+n*w x)
  let D := fun (n : ℕ) (t x : ℝ) => (a (x,t)-F n t x*b (x,t))/(B (x,t)+n*w x)
  have slice (n : ℕ) (t : ℝ) (ht : t ∈ U) (x : ℝ) (hx : x ∈ Icc l r) :
      HasDerivAt (fun u => F n u x) (D n t x) t ∧ |F n t x| ≤ q n x ∧ |D n t x| ≤ q n x := by
    obtain ⟨hl,hu⟩ := good (mk_mem_prod (hV hx) ht)
    change s < B (x,t) at hl
    change |A (x,t)|+|a (x,t)|+|b (x,t)| < C at hu
    have h₁ : |A (x,t)| ≤ C := by linarith [abs_nonneg (a (x,t)),abs_nonneg (b (x,t))]
    have h₂ : |a (x,t)| ≤ C := by linarith [abs_nonneg (A (x,t)),abs_nonneg (b (x,t))]
    have h₃ : |b (x,t)| ≤ C := by linarith [abs_nonneg (A (x,t)),abs_nonneg (a (x,t))]
    have nw : 0 ≤ (n:ℝ)*w x := mul_nonneg (Nat.cast_nonneg _) (hn x hx)
    have dp : 0 < B (x,t)+n*w x := add_pos_of_pos_of_nonneg (sp.trans hl) nw
    have ds : 0 < s+n*w x := add_pos_of_pos_of_nonneg sp nw
    have dd : s+(n:ℝ)*w x ≤ B (x,t)+n*w x := add_le_add hl.le le_rfl
    have da := (hA.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun t : ℝ => (x,t)))).differentiable (by simp) t
    have db := (hB.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun t : ℝ => (x,t)))).differentiable (by simp) t
    have dA : HasDerivAt (fun u => A (x,u)) (a (x,t)) t := da.hasDerivAt
    have dB : HasDerivAt (fun u => B (x,u)) (b (x,t)) t := db.hasDerivAt
    have fbound : |F n t x| ≤ C/(s+n*w x) := by
      dsimp only [F]
      rw [abs_div,abs_of_pos dp]
      exact div_le_div₀ Cp.le h₁ ds dd
    have weak := fbound.trans (div_le_div_of_nonneg_left Cp.le sp (le_add_of_nonneg_right nw))
    refine ⟨(dA.div (dB.add_const _) dp.ne').congr_deriv ?_,
      fbound.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (div_nonneg Cp.le sp.le) Cp.le)) ds.le),?_⟩
    · dsimp [D,F]
      field_simp [dp.ne']
    · dsimp only [D,q]
      rw [abs_div,abs_of_pos dp]
      apply div_le_div₀ Kp _ ds dd
      exact (abs_sub ..).trans (add_le_add h₂ ((abs_mul ..).le.trans (mul_le_mul weak h₃ (abs_nonneg _) (div_nonneg Cp.le sp.le))))
  have qcont (n : ℕ) : ContinuousOn (q n) (Icc l r) :=
    continuousOn_const.div (continuous_const.add (continuous_const.mul hw)).continuousOn
      (fun x hx => (add_pos_of_pos_of_nonneg sp (mul_nonneg (Nat.cast_nonneg _) (hn x hx))).ne')
  refine ⟨fun n => ∫ x in l..r, q n x,majorant_limit lr sp Kp w hw hn hp,?_⟩
  intro n t ht
  have mf (u : ℝ) : Measurable (F n u) :=
    (hA.continuous.comp (continuous_id.prodMk continuous_const)).measurable.div
      ((hB.continuous.comp (continuous_id.prodMk continuous_const)).measurable.add (measurable_const.mul hw.measurable))
  have md (u : ℝ) : Measurable (D n u) :=
    ((ha.comp (continuous_id.prodMk continuous_const)).measurable.sub
      ((mf u).mul (hb.comp (continuous_id.prodMk continuous_const)).measurable)).div
        ((hB.continuous.comp (continuous_id.prodMk continuous_const)).measurable.add (measurable_const.mul hw.measurable))
  have hc : ContinuousOn (F n t) (Icc l r) :=
    (hA.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.div
      (((hB.continuous.comp (continuous_id.prodMk continuous_const)).add (continuous_const.mul hw)).continuousOn)
      (fun x hx => (add_pos_of_pos_of_nonneg (pos x hx t ht) (mul_nonneg (Nat.cast_nonneg _) (hn x hx))).ne')
  have inc : uIoc l r ⊆ Icc l r := uIoc_of_le lr ▸ Ioc_subset_Icc_self
  obtain ⟨_,hd⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (ho.mem_nhds (hU ht)) (Eventually.of_forall fun u => (mf u).aestronglyMeasurable)
    (hc.intervalIntegrable_of_Icc lr) (md t).aestronglyMeasurable
    (Eventually.of_forall fun x hx u hu => (Real.norm_eq_abs _).trans_le (slice n u hu x (inc hx)).2.2)
    ((qcont n).intervalIntegrable_of_Icc lr) (Eventually.of_forall fun x hx u hu => (slice n u hu x (inc hx)).1)
  refine ⟨hd.differentiableAt,max_le (integral_bound lr (qcont n) (fun x hx => (slice n t (hU ht) x hx).2.1)) ?_⟩
  rw [hd.deriv]
  exact integral_bound lr (qcont n) (fun x hx => (slice n t (hU ht) x hx).2.2)

end Waterdrop.WeightedEdge
