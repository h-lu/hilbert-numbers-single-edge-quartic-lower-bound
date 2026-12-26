module

public import Waterdrop.Algebra.OuterTests
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! A strict ordering of node sizes and of signed weights makes the centered
moment equations nonsingular. All estimates are along the same filter. -/

@[expose] public noncomputable section

namespace Waterdrop.ScaleSeparation

open Polynomial Lagrange CenteredMoments OuterTests Filter
open scoped Polynomial BigOperators Topology

variable {ι β : Type*} [LinearOrder ι] {f : Filter β}
variable {s I J : Finset ι} {a w : β → ι → ℝ}

/-- Separation hypotheses for all the nodes and weights, along one parameter
filter. Absolute-value ratio bounds of order (O(τ)) imply these limits. -/
structure Separated (f : Filter β) (s : Finset ι) (a w : β → ι → ℝ) : Prop where
  nonzero : ∀ᶠ t in f, ∀ i ∈ s, a t i ≠ 0 ∧ w t i ≠ 0
  nodes : ∀ i ∈ s, ∀ j ∈ s, i < j → Tendsto (fun t ↦ a t i / a t j) f (𝓝 0)
  weights : ∀ i ∈ s, ∀ j ∈ s, i < j → Tendsto (fun t ↦ w t i / w t j) f (𝓝 0)

/-- Even with signed weights the last summand controls the total. -/
theorem Separated.sum_div_last (h : Separated f s a w) (hs : s.Nonempty) :
    Tendsto (fun t ↦ (∑ i ∈ s, w t i) / w t (s.max' hs)) f (𝓝 1) := by
  let m := s.max' hs
  have hm : m ∈ s := s.max'_mem hs
  have each (i : ι) (hi : i ∈ s) :
      Tendsto (fun t ↦ w t i / w t m) f (𝓝 (if i = m then 1 else 0)) := by
    by_cases eq : i = m
    · subst i
      simp only [ite_true]
      apply tendsto_const_nhds.congr'
      filter_upwards [h.nonzero] with t hn
      rw [div_self (hn m hm).2]
    · simpa only [eq, ite_false] using h.weights i hi m hm (lt_of_le_of_ne (s.le_max' i hi) eq)
  simpa only [Finset.sum_div, Finset.sum_ite_eq', hm, ite_true] using tendsto_finsetSum s each

theorem Separated.distinct (h : Separated f s a w) : ∀ᶠ t in f, Set.InjOn (a t) s := by
  have pair (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) : ∀ᶠ t in f,
      i < j → a t i ≠ a t j := by
    by_cases hij : i < j
    · filter_upwards [h.nonzero, (h.nodes i hi j hj hij).eventually_ne zero_ne_one] with t hz ht _ he
      exact ht (by rw [he, div_self (hz j hj).1])
    · exact Filter.Eventually.of_forall fun _ hl ↦ (hij hl).elim
  filter_upwards [(s.eventually_all).2 (fun i hi ↦ (s.eventually_all).2 (pair i hi))] with t ht
  intro i hi j hj he
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (ht i hi j hj hlt he).elim
  · exact heq
  · exact (ht j hj i hi hgt he.symm).elim

private theorem ratio_rescaled (x y z d : ℝ) (hd : d ≠ 0) :
    (x-y)/(z-y) = (x/d-y/d)/(z/d-y/d) := by
  rw [← sub_div, ← sub_div, div_div_div_cancel_right₀ hd]

/-- At every inner node the cardinal polynomial of an outer node tends to
a fixed real number, independent of the inner node. -/
def cardinalLimit (J : Finset ι) (j : ι) : ℝ :=
  ∏ l ∈ J.erase j, if j < l then 1 else 0

theorem cardinal_tendsto (h : Separated f (I ∪ J) a w)
    (hij : ∀ i ∈ I, ∀ j ∈ J, i < j) {i j : ι} (hi : i ∈ I) (hj : j ∈ J) :
    Tendsto (fun t ↦ (Lagrange.basis J (a t) j).eval (a t i)) f (𝓝 (cardinalLimit J j)) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X,
    cardinalLimit]
  apply tendsto_finsetProd
  intro l hl
  obtain ⟨hlj,hl⟩ := Finset.mem_erase.mp hl
  have iu : i ∈ I ∪ J := Finset.mem_union_left _ hi
  have ju : j ∈ I ∪ J := Finset.mem_union_right _ hj
  have lu : l ∈ I ∪ J := Finset.mem_union_right _ hl
  have hil := h.nodes i iu l lu (hij i hi l hl)
  have hji := h.nodes i iu j ju (hij i hi j hj)
  have one : Tendsto (fun _ : β ↦ (1 : ℝ)) f (𝓝 1) := tendsto_const_nhds
  rcases lt_or_gt_of_ne hlj with hlt | hgt
  · have hlj' := h.nodes l lu j ju hlt
    have lim : Tendsto (fun t ↦ (a t i/a t j-a t l/a t j)/(1-a t l/a t j)) f (𝓝 0) := by
      simpa [Pi.div_def] using (hji.sub hlj').div (one.sub hlj') (show (1:ℝ)-0 ≠ 0 by norm_num)
    simp only [not_lt.mpr hlt.le, ite_false]
    apply lim.congr'
    filter_upwards [h.nonzero] with t ht
    rw [← div_self (ht j ju).1, ← ratio_rescaled _ _ _ _ (ht j ju).1]
    ring
  · have hjl := h.nodes j ju l lu hgt
    have lim : Tendsto (fun t ↦ (a t i/a t l-1)/(a t j/a t l-1)) f (𝓝 1) := by
      simpa [Pi.div_def] using (hil.sub one).div (hjl.sub one) (show (0:ℝ)-1 ≠ 0 by norm_num)
    simp only [hgt, ite_true]
    apply lim.congr'
    filter_upwards [h.nonzero] with t ht
    rw [← div_self (ht l lu).1, ← ratio_rescaled _ _ _ _ (ht l lu).1]
    ring

def scaleProduct (J : Finset ι) (a : ι → ℝ) : ℝ := ∏ l ∈ J, -a l

def scaledValue (J : Finset ι) (a : ι → ℝ) (i : ι) : ℝ :=
  ∏ l ∈ J, (1 - a i / a l)

omit [LinearOrder ι] in
theorem nodal_eval_scaled (J : Finset ι) (a : ι → ℝ) (hn : ∀ l ∈ J, a l ≠ 0) (i : ι) :
    (nodal J a).eval (a i) = scaleProduct J a * scaledValue J a i := by
  rw [eval_nodal, scaleProduct, scaledValue, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l hl
  field_simp [hn l hl]
  ring

theorem scaled_tendsto (h : Separated f (I ∪ J) a w)
    (hij : ∀ i ∈ I, ∀ j ∈ J, i < j) {i : ι} (hi : i ∈ I) :
    Tendsto (fun t ↦ scaledValue J (a t) i) f (𝓝 1) := by
  have one : Tendsto (fun _ : β ↦ (1 : ℝ)) f (𝓝 1) := tendsto_const_nhds
  have p := tendsto_finsetProd J (fun j hj ↦ one.sub
    (h.nodes i (Finset.mem_union_left _ hi) j (Finset.mem_union_right _ hj) (hij i hi j hj)))
  simpa [scaledValue, show (1:ℝ)-0 = 1 by ring] using p

theorem scaled_sum_tendsto (h : Separated f (I ∪ J) a w)
    (hij : ∀ i ∈ I, ∀ j ∈ J, i < j) :
    Tendsto (fun t ↦ ∑ i ∈ I, scaledValue J (a t) i) f (𝓝 (I.card : ℝ)) := by
  simpa using (tendsto_finsetSum I (fun i hi ↦ scaled_tendsto h hij hi))

omit [LinearOrder ι] in
theorem divisor_sum_eq_scale (I J : Finset ι) (a : ι → ℝ) (hn : ∀ l ∈ J, a l ≠ 0) :
    divisorSum I J a = scaleProduct J a * ∑ i ∈ I, scaledValue J a i := by
  simp [divisorSum, nodal_eval_scaled J a hn, Finset.mul_sum]

omit [LinearOrder ι] in
private theorem scale_ne (J : Finset ι) (a : ι → ℝ) (hn : ∀ l ∈ J, a l ≠ 0) :
    scaleProduct J a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l hl ↦ neg_ne_zero.mpr (hn l hl)

theorem divisor_sum_eventually_ne (h : Separated f (I ∪ J) a w)
    (hij : ∀ i ∈ I, ∀ j ∈ J, i < j) (hne : I.Nonempty) :
    ∀ᶠ t in f, divisorSum I J (a t) ≠ 0 := by
  filter_upwards [h.nonzero, (scaled_sum_tendsto h hij).eventually_ne
    (Nat.cast_ne_zero.mpr hne.card_ne_zero)] with t hn hd
  have hw (l : ι) (hl : l ∈ J) := (hn l (Finset.mem_union_right _ hl)).1
  rw [divisor_sum_eq_scale I J (a t) hw]
  exact mul_ne_zero (scale_ne J (a t) hw) hd

/-- This limit also holds at the innermost outer node, where the original
(unadjusted) cardinal has a different limit. -/
theorem adjusted_tendsto (h : Separated f (I ∪ J) a w)
    (hij : ∀ i ∈ I, ∀ j ∈ J, i < j) (hne : I.Nonempty) {i j : ι}
    (hi : i ∈ I) (hj : j ∈ J) :
    Tendsto (fun t ↦ (adjusted I J (a t) j).eval (a t i)) f (𝓝 (-(I.card : ℝ)⁻¹)) := by
  have hc : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_ne_zero
  have one : Tendsto (fun _ : β ↦ (1 : ℝ)) f (𝓝 1) := tendsto_const_nhds
  have lim := (cardinal_tendsto h hij hi hj).sub
    (((one.add (tendsto_finsetSum I (fun l hl ↦ cardinal_tendsto h hij hl hj))).div
      (scaled_sum_tendsto h hij) hc).mul (scaled_tendsto h hij hi))
  have hval : cardinalLimit J j - (1+∑ _l ∈ I, cardinalLimit J j)/(I.card : ℝ)*1 =
      -(I.card : ℝ)⁻¹ := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  rw [← hval]
  apply lim.congr'
  filter_upwards [h.nonzero] with t hn
  have hJ (l : ι) (hl : l ∈ J) := (hn l (Finset.mem_union_right _ hl)).1
  have he := scale_ne J (a t) hJ
  simp only [Pi.div_apply, adjusted, eval_sub, eval_mul, eval_C, nodal_eval_scaled J (a t) hJ,
    divisor_sum_eq_scale I J (a t) hJ]
  field_simp [he]

theorem inner_row_tendsto (h : Separated f (I ∪ J) a w)
    (hij : ∀ i ∈ I, ∀ j ∈ J, i < j) (hne : I.Nonempty) {j : ι} (hj : j ∈ J) :
    Tendsto (fun t ↦ innerRow I J (a t) (w t) j) f (𝓝 0) := by
  have row := tendsto_finsetSum I (fun i hi ↦
    (((h.weights i (Finset.mem_union_left _ hi) j (Finset.mem_union_right _ hj)
      (hij i hi j hj)).mul (adjusted_tendsto h hij hne hi hj)).abs.mul
      (tendsto_finsetSum J (fun l hl ↦ (cardinal_tendsto h hij hi hl).abs))))
  simpa [innerRow] using row

/-- Eventual nonsingularity follows from the ratio hypotheses and one inner
node, for any outer suffix. -/
theorem eventually_nondegenerate (h : Separated f (I ∪ J) a w)
    (hij : ∀ i ∈ I, ∀ j ∈ J, i < j) (hne : I.Nonempty) :
    ∀ᶠ t in f, Nondegenerate (I ∪ J) (a t) (w t) J.card := by
  have rows : ∀ᶠ t in f, ∀ j ∈ J, innerRow I J (a t) (w t) j < 1 :=
    J.eventually_all.2 fun j hj ↦ (inner_row_tendsto h hij hne hj).eventually_lt_const zero_lt_one
  have hdis : Disjoint I J := Finset.disjoint_left.mpr fun i hi hj ↦ (lt_irrefl i) (hij i hi i hj)
  filter_upwards [h.distinct, h.nonzero, divisor_sum_eventually_ne h hij hne, rows] with t hd hn hs hr
  exact nondegenerate_of_row_lt_one hdis (a t) (w t) (hd.mono Finset.subset_union_right) hs
    (fun j hj ↦ (hn j (Finset.mem_union_right _ hj)).2) hr

end Waterdrop.ScaleSeparation
