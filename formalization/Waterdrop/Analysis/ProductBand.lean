module

public import Mathlib

/-! Area of a thin energy band in the unit positive square at a product
saddle. Both estimates use the same half-open convention as a difference
of two open superlevel sets. -/

@[expose] public noncomputable section
namespace Waterdrop.ProductBand
open Set MeasureTheory Real
open scoped ENNReal

def band (a b : ℝ) : Set (ℝ×ℝ) :=
  {p | p.1∈Icc 0 1 ∧ p.2∈Icc 0 1 ∧ p.1*p.2∈Ioc a b}

theorem measurable_band (a b : ℝ) : MeasurableSet (band a b) :=
  (measurable_fst measurableSet_Icc).inter ((measurable_snd measurableSet_Icc).inter
    ((measurable_fst.mul measurable_snd) measurableSet_Ioc))

/-- The shared upper bound for a band touching zero and a band with
positive lower endpoint. -/
def modulus (a b : ℝ) := (b-a)*(1+|log (if a=0 then b else a)|)

theorem modulus_nonneg {a b : ℝ} (h : a≤b) : 0 ≤ modulus a b := by
  unfold modulus
  positivity

private theorem between_oc {f g : ℝ→ℝ} {s : Set ℝ} (hf : Measurable f) (hg : Measurable g)
    (hs : MeasurableSet s) :
    volume {p : ℝ×ℝ | p.1∈s ∧ p.2∈Ioc (f p.1) (g p.1)}=volume (regionBetween f g s) := by
  change volume.prod volume _=volume.prod volume _
  rw [Measure.prod_apply (measurableSet_region_between_oc hf hg hs),
    Measure.prod_apply (measurableSet_regionBetween hf hg hs)]
  apply lintegral_congr
  intro x
  by_cases hx : x∈s <;> simp [regionBetween,hx]
  change volume (Ioc (f x) (g x))=volume (Ioo (f x) (g x))
  rw [Real.volume_Ioc,Real.volume_Ioo]

/-- Exact area under two reciprocal graphs away from the singular axis. -/
theorem reciprocal_area {k a b : ℝ} (hk : 0<k) (k1 : k≤1) (hab : a≤b) :
    volume {p : ℝ×ℝ | p.1∈Ioc k 1 ∧ p.2∈Ioc (a/p.1) (b/p.1)} =
      ENNReal.ofReal ((b-a)*(-log k)) := by
  have cont (r : ℝ) : ContinuousOn (fun x : ℝ => r/x) (Icc k 1) :=
    continuousOn_const.div continuousOn_id (fun _ hx => (hk.trans_le hx.1).ne')
  have integ (r : ℝ) : IntegrableOn (fun x : ℝ => r/x) (Ioc k 1) :=
    ((cont r).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [between_oc (f := fun x => a/x) (g := fun x => b/x) (s := Ioc k 1)
    (measurable_const.div measurable_id) (measurable_const.div measurable_id) measurableSet_Ioc]
  change volume.prod volume _=_
  rw [volume_regionBetween_eq_integral (integ a) (integ b) measurableSet_Ioc
    (fun x hx => div_le_div_of_nonneg_right hab (hk.trans hx.1).le)]
  apply congrArg
  rw [← intervalIntegral.integral_of_le k1]
  calc
    _ = ∫ x in k..1, (b-a)*(1/x) := intervalIntegral.integral_congr fun x _ => by
      change b/x-a/x=(b-a)*(1/x)
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul,integral_one_div_of_pos hk zero_lt_one]; simp

theorem volume_positive {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤1) :
    volume (band a b) ≤ ENNReal.ofReal ((b-a)*(-log a)) := by
  rw [← reciprocal_area ha (hab.trans hb) hab]
  apply measure_mono
  rintro ⟨x,y⟩ ⟨hx,hy,hp⟩
  have low := hp.1.trans_le (mul_le_of_le_one_right hx.1 hy.2)
  have pos := ha.trans low
  exact ⟨⟨low,hx.2⟩,(div_lt_iff₀ pos).2 (mul_comm x y ▸ hp.1),
    (le_div_iff₀ pos).2 (mul_comm x y ▸ hp.2)⟩

theorem volume_zero {b : ℝ} (hb : 0<b) (h1 : b≤1) :
    volume (band 0 b) ≤ ENNReal.ofReal (b*(1-log b)) := by
  let R := Icc 0 b ×ˢ Icc (0:ℝ) 1
  let U := {p : ℝ×ℝ | p.1∈Ioc b 1 ∧ p.2∈Ioc (0/p.1) (b/p.1)}
  have cover : band 0 b ⊆ R∪U := by
    rintro ⟨x,y⟩ ⟨hx,hy,hp⟩
    by_cases h : x≤b
    · exact Or.inl ⟨⟨hx.1,h⟩,hy⟩
    · have pos := hb.trans (lt_of_not_ge h)
      exact Or.inr ⟨⟨lt_of_not_ge h,hx.2⟩,(div_lt_iff₀ pos).2 (mul_comm x y ▸ hp.1),
        (le_div_iff₀ pos).2 (mul_comm x y ▸ hp.2)⟩
  have volR : volume R=ENNReal.ofReal b := by
    change volume.prod volume (_ ×ˢ _)=_
    rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
    simp
  have volU := reciprocal_area (a := 0) hb h1 hb.le
  calc
    _ ≤ volume R+volume U := (measure_mono cover).trans (measure_union_le _ _)
    _ = _ := by
      rw [volR,show volume U=_ from volU,sub_zero]
      rw [← ENNReal.ofReal_add hb.le (mul_nonneg hb.le (neg_nonneg.mpr (log_nonpos hb.le h1)))]
      congr 1
      ring

theorem volume_le {a b : ℝ} (ha : 0≤a) (hab : a<b) (hb : b≤1) :
    volume (band a b)≤ENNReal.ofReal (modulus a b) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simpa [modulus,abs_of_nonpos (log_nonpos hab.le hb),sub_eq_add_neg] using volume_zero hab hb
  · apply (volume_positive h hab.le hb).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold modulus
    rw [ite_eq_right h.ne']
    gcongr
    linarith [neg_le_abs (log a)]

end Waterdrop.ProductBand
