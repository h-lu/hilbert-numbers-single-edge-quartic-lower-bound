module

public import Waterdrop.Pencil.MovingRoots
public import Waterdrop.Pencil.Signs

/-! A single rational width for the contour (2.1) on compact real inputs.
The width is chosen before the positive node scale. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Complex Set Filter
open scoped Topology

def teardropInterior (K : ℝ) : Set ℂ :=
  {z | z.im ∈ Ioo 0 (1/4 : ℝ) ∧ z.re^2 < 16*K^2*z.im^2*(1-4*z.im)}

theorem limitingNode_continuous (n i : ℕ) {η : ℝ} (hη : 0<η) :
    Continuous (limitingNode n i η) := by
  unfold limitingNode rootLimit
  fun_prop (disch := exact fun t => sub_ne_zero.mpr (real_ne_platform hη n (i+1) t))

/-- On compact inputs where the limiting heights have strict signs, one
rational teardrop contains every moving upper root and excludes all lower
ones for every sufficiently small positive scale. -/
theorem compact_teardrop (n s : ℕ) {η : ℝ} (hη : 0<η) (γ : ℝ) {T : Set ℝ} (hT : IsCompact T)
    (nonreal : ∀ t ∈ T, ∀ i<n, (limitingNode n i η t).im ≠ 0) :
    ∃ K : ℚ, 0<K ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ t ∈ T, ∀ i<n,
      (0 < (limitingNode n i η t).im → movingPole n s i η γ τ t ∈ teardropInterior K) ∧
      ((limitingNode n i η t).im < 0 → (movingPole n s i η γ τ t).im < 0) := by
  let l := fun i => limitingNode n i η
  let angle := fun i t => |(l i t).re| / |(l i t).im|
  let total := fun t => ∑ i ∈ Finset.range n, angle i t
  have lc (i : ℕ) : Continuous (l i) := limitingNode_continuous n i hη
  have ca (i : ℕ) (hi : i<n) : ContinuousOn (angle i) T :=
    (continuous_re.comp (lc i)).abs.continuousOn.div (continuous_im.comp (lc i)).abs.continuousOn
      (fun t ht => abs_ne_zero.mpr (nonreal t ht i hi))
  have ctotal : ContinuousOn total T :=
    continuousOn_finsetSum _ (fun i hi => ca i (Finset.mem_range.mp hi))
  obtain ⟨B,hB⟩ := hT.bddAbove_image ctotal
  obtain ⟨K,hK⟩ := exists_rat_gt (max B 0)
  have pos : 0<(K:ℝ) := (le_max_right B 0).trans_lt hK
  have bound (t : ℝ) (ht : t ∈ T) (i : ℕ) (hi : i<n) : |(l i t).re| < 2*(K:ℝ)*|(l i t).im| := by
    have minor : angle i t ≤ total t := Finset.single_le_sum
      (f := fun j => angle j t) (fun j _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_range.mpr hi)
    have major := hB (mem_image_of_mem total ht)
    apply (div_lt_iff₀ (abs_pos.mpr (nonreal t ht i hi))).mp
    exact minor.trans_lt (major.trans_lt (by linarith [le_max_left B 0]))
  let W := fun (τ t : ℝ) (i : ℕ) =>
    (0 < (l i t).im → movingPole n s i η γ τ t ∈ teardropInterior K) ∧
    ((l i t).im < 0 → (movingPole n s i η γ τ t).im < 0)
  have near (t : ℝ) (ht : t ∈ T) (i : ℕ) (hi : i<n) :
      ∀ᶠ q : ℝ × ℝ in 𝓝 (0,t), 0<q.1 → W q.1 q.2 i := by
    let v := fun q : ℝ × ℝ => movingValue n s i η γ q.1 q.2
    let w := fun q : ℝ × ℝ => movingPole n s i η γ q.1 q.2
    have vc : ContinuousAt v (0,t) := (movingValue_smooth hi hη γ t).continuousAt
    have vr := continuous_re.continuousAt.comp (x := (0,t)) (f := v) vc
    have vi := continuous_im.continuousAt.comp (x := (0,t)) (f := v) vc
    have li : Continuous (fun q : ℝ × ℝ => (l i q.2).im) :=
      (continuous_im.comp (lc i)).comp continuous_snd
    have atZero : v (0,t) = l i t := movingValue_zero hi hη γ t
    have wc : ContinuousAt w (0,t) :=
      ((continuous_ofReal.comp continuous_fst).continuousAt.pow _).mul vc
    have wz : w (0,t) = 0 := by simp [w,movingPole,zero_pow (by omega : n-i ≠ 0)]
    have below : ∀ᶠ q in 𝓝 (0,t), (w q).im < 1/16 :=
      (continuous_im.continuousAt.comp (x := (0,t)) (f := w) wc).eventually_lt continuousAt_const (by change (w (0,t)).im < 1/16; rw [wz]; norm_num)
    have sameSign : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,t), 0 < (v q).im*(l i q.2).im :=
      continuousAt_const.eventually_lt (vi.mul li.continuousAt) (by
        change 0 < (v (0,t)).im*(l i t).im
        rw [atZero]
        exact mul_self_pos.mpr (nonreal t ht i hi))
    have sector : ∀ᶠ q in 𝓝 (0,t), |(v q).re| < 2*(K:ℝ)*|(v q).im| :=
      vr.abs.eventually_lt (continuousAt_const.mul vi.abs) (by
        change |(v (0,t)).re| < 2*(K:ℝ)*|(v (0,t)).im|
        rw [atZero]
        exact bound t ht i hi)
    filter_upwards [below,sameSign,sector] with q height sign angleBound scalePos
    let a := q.1^(n-i)
    have apos : 0<a := pow_pos scalePos _
    have xy : w q = (a:ℂ)*v q := by simp only [w,movingPole,a,ofReal_pow,v]
    have hx : (w q).re = a*(v q).re := by rw [xy]; simp
    have hy : (w q).im = a*(v q).im := by rw [xy]; simp
    constructor
    · intro upper
      have vu : 0<(v q).im := pos_of_mul_pos_left sign upper.le
      apply sector_inside pos (hy ▸ mul_pos apos vu) height
      rw [hx,hy,abs_mul,abs_of_pos apos]
      rw [abs_of_pos vu] at angleBound
      linarith only [mul_lt_mul_of_pos_left angleBound apos]
    · intro lower
      have vl : (v q).im<0 := neg_of_mul_pos_left sign lower.le
      exact hy ▸ mul_neg_of_pos_of_neg apos vl
  have all : ∀ᶠ τ in 𝓝 (0:ℝ), ∀ t ∈ T, ∀ i<n, 0<τ → W τ t i := by
    apply hT.eventually_forall_of_forall_eventually
    intro t ht
    exact ((Finset.range n).eventually_all.mpr (fun i hi => near t ht i (Finset.mem_range.mp hi))).mono
      (fun _ h i hi => h i (Finset.mem_range.mpr hi))
  refine ⟨K,by exact_mod_cast pos,?_⟩
  filter_upwards [all.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with τ hτ (h : 0<τ)
  exact fun t ht i hi => hτ t ht i hi h

end Waterdrop.Pencil
