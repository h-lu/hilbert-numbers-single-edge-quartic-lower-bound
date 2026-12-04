module

public import Waterdrop.Algebra.ScaledResidues

/-! Inner and outer fixed-node asymptotics from Appendix A.2. The last
inner signed weight determines all the outer interpolation values. -/

@[expose] public noncomputable section

namespace Waterdrop.FixedNodeValues

open Polynomial Lagrange CenteredMoments OuterTests ScaleSeparation ScaledResidues SeparatedMoments Filter
open scoped Polynomial BigOperators Topology

variable {ι β : Type*} [LinearOrder ι] {f : Filter β} {I J : Finset ι} {a w : β → ι → ℝ}

private theorem outer_equation {p : ℝ[X]} {c : ℝ} (a w : ι → ℝ) (hd : Disjoint I J)
    (ha : Set.InjOn a J) (hS : divisorSum I J a ≠ 0)
    (hm : ∀ m ≤ J.card, NodeMoments.moment (I∪J) a (fun i ↦ w i*p.eval (a i)-c) m = 0)
    {j : ι} (hj : j ∈ J) :
    w j*p.eval (a j) = -∑ i ∈ I, w i*p.eval (a i)*(adjusted I J a j).eval (a i) := by
  let v := fun i ↦ w i*p.eval (a i)
  let q := adjusted I J a j
  have he := ((moments_iff_centered _ ⟨j, Finset.mem_union_right _ hj⟩ a v c J.card).1 hm).2 q
    (adjusted_degree I J a ha hj) (adjusted_mean hd a ha hj hS)
  have hout : ∑ l ∈ J, v l*q.eval (a l) = v j := by
    rw [Finset.sum_congr rfl (fun l hl ↦ congrArg (v l * ·) (adjusted_outer I J a ha hj hl))]
    simp [hj, mul_ite]
  rw [test, Finset.sum_union hd, hout] at he
  change v j = -∑ i ∈ I, v i*q.eval (a i)
  linarith

private theorem scaleProduct_eventually_ne (h : Separated f (I∪J) a w) :
    ∀ᶠ t in f, scaleProduct J (a t) ≠ 0 := by
  filter_upwards [h.nonzero] with t hn
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ neg_ne_zero.mpr (hn j (Finset.mem_union_right _ hj)).1

/-- At an inner node the monic solution divided by the natural outer
scale product tends to one, including the case of no outer nodes. -/
theorem inner_value (h : Separated f (I∪J) a w)
    (hij : ∀ i ∈ I, ∀ j ∈ J, i < j) (hne : I.Nonempty)
    (p : β → ℝ[X]) (c : β → ℝ) (hsol : ∀ᶠ t in f, (p t).Monic ∧ (p t).natDegree = J.card ∧
      ∀ m ≤ J.card, NodeMoments.moment (I∪J) (a t) (fun i ↦ w t i*(p t).eval (a t i)-c t) m = 0)
    {i : ι} (hi : i ∈ I) :
    Tendsto (fun t ↦ (p t).eval (a t i)/scaleProduct J (a t)) f (𝓝 1) := by
  have lim : Tendsto (fun t ↦ 1+∑ j ∈ J, residue J (a t) (p t) j*kernelEntry (a t) i j) f (𝓝 1) := by
    simpa using (tendsto_finsetSum J fun j hj ↦
      (residue_tendsto h hij hne p c hsol hj).mul (kernelEntry_tendsto h hij hi hj)).const_add 1
  have ratio : Tendsto (fun t ↦ (p t).eval (a t i)/(nodal J (a t)).eval (a t i)) f (𝓝 1) := by
    apply lim.congr'
    filter_upwards [h.distinct, h.nonzero, hsol] with t hd hn hs
    have haz (j : ι) (hj : j ∈ J) : a t i ≠ a t j := fun e ↦ (ne_of_lt (hij i hi j hj))
      (hd (Finset.mem_union_left _ hi) (Finset.mem_union_right _ hj) e)
    exact (quotient J (a t) (p t) hs.1 hs.2.1 (hd.mono Finset.subset_union_right)
      (fun j hj ↦ (hn j (Finset.mem_union_right _ hj)).1) haz).symm
  have hlim := ratio.mul (scaled_tendsto h hij hi)
  rw [mul_one] at hlim
  apply hlim.congr'
  filter_upwards [h.nonzero, (scaled_tendsto h hij hi).eventually_ne one_ne_zero,
    scaleProduct_eventually_ne h] with t hn hsc hprod
  rw [nodal_eval_scaled J (a t) (fun j hj ↦ (hn j (Finset.mem_union_right _ hj)).1) i]
  field_simp

/-- At any outer node the weighted interpolation value is asymptotic to
the largest inner weight times the outer scale product divided by |I|. -/
theorem outer_value (h : Separated f (I∪J) a w)
    (hij : ∀ i ∈ I, ∀ j ∈ J, i < j) (hne : I.Nonempty)
    (p : β → ℝ[X]) (c : β → ℝ) (hsol : ∀ᶠ t in f, (p t).Monic ∧ (p t).natDegree = J.card ∧
      ∀ m ≤ J.card, NodeMoments.moment (I∪J) (a t) (fun i ↦ w t i*(p t).eval (a t i)-c t) m = 0)
    {j : ι} (hj : j ∈ J) :
    Tendsto (fun t ↦ w t j*(p t).eval (a t j)/(w t (I.max' hne)*scaleProduct J (a t)))
      f (𝓝 (I.card : ℝ)⁻¹) := by
  let m := I.max' hne
  have hm : m ∈ I := Finset.max'_mem I hne
  have hw (i : ι) (hi : i ∈ I) : Tendsto (fun t ↦ w t i/w t m) f (𝓝 (if i = m then 1 else 0)) := by
    by_cases he : i = m
    · subst i
      simp only [ite_true]
      apply tendsto_const_nhds.congr'
      filter_upwards [h.nonzero] with t hn
      rw [div_self (hn m (Finset.mem_union_left _ hm)).2]
    · simp only [he, ite_false]
      exact h.weights i (Finset.mem_union_left _ hi) m (Finset.mem_union_left _ hm)
        (lt_of_le_of_ne (Finset.le_max' _ i hi) he)
  have hsum := (tendsto_finsetSum I fun i hi ↦
    ((hw i hi).mul (inner_value h hij hne p c hsol hi)).mul (adjusted_tendsto h hij hne hi hj)).neg
  simp only [mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hm, ite_true, neg_neg] at hsum
  apply hsum.congr'
  have hdis : Disjoint I J := Finset.disjoint_left.mpr fun i hi hj ↦ (lt_irrefl i) (hij i hi i hj)
  filter_upwards [h.distinct, h.nonzero, divisor_sum_eventually_ne h hij hne, hsol,
    scaleProduct_eventually_ne h] with t ha hn hs hp hpr
  rw [outer_equation (a t) (w t) hdis (ha.mono Finset.subset_union_right) hs hp.2.2 hj,
    neg_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change w t i/w t m * ((p t).eval (a t i)/scaleProduct J (a t)) *
      (adjusted I J (a t) j).eval (a t i) =
    (w t i*(p t).eval (a t i)*(adjusted I J (a t) j).eval (a t i)) /
      (w t m*scaleProduct J (a t))
  field_simp [(hn m (Finset.mem_union_left _ hm)).2, hpr]

/-- Every fixed node eventually has a nonzero interpolation value. Hence its
factor in the original divisor retains its prescribed multiplicity. -/
theorem eventually_all_nonzero (h : Separated f (I∪J) a w)
    (hij : ∀ i ∈ I, ∀ j ∈ J, i < j) (hne : I.Nonempty)
    (p : β → ℝ[X]) (c : β → ℝ) (hsol : ∀ᶠ t in f, (p t).Monic ∧ (p t).natDegree = J.card ∧
      ∀ m ≤ J.card, NodeMoments.moment (I∪J) (a t) (fun i ↦ w t i*(p t).eval (a t i)-c t) m = 0) :
    ∀ᶠ t in f, ∀ i ∈ I∪J, (p t).eval (a t i) ≠ 0 := by
  apply (I∪J).eventually_all.2
  intro i hi
  rcases Finset.mem_union.mp hi with hin | hout
  · filter_upwards [(inner_value h hij hne p c hsol hin).eventually_ne one_ne_zero] with t ht he
    exact ht (by rw [he, zero_div])
  · have hn : (I.card:ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hne.card_ne_zero)
    filter_upwards [(outer_value h hij hne p c hsol hout).eventually_ne hn] with t ht he
    exact ht (by rw [he, mul_zero, zero_div])

/-- Specialization of the last paragraph of A.2 to the manuscript nodes and
the exact moment solution. The additional factor X^q is nonzero at all nodes. -/
theorem retained_fixed_nodes {n k : ℕ} (hk : k < n) {c : ℕ → ℝ} (w : ℝ → ℕ → ℝ)
    (h : Separated (𝓝[>] (0:ℝ)) (Finset.range n) (node n c) w)
    (u : ℝ → ℝ[X] × ℝ) (hu : ∀ᶠ τ in 𝓝[>] (0:ℝ), Solves n k (node n c τ) (w τ) (u τ)) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ i < n, ∀ q : ℕ, (X^q*(u τ).1).eval (node n c τ i) ≠ 0 := by
  let I := Finset.range (n-k)
  let J := Finset.Ico (n-k) n
  have hU : I ∪ J = Finset.range n := by
    ext i
    simp [I, J]
    omega
  have hJ : J.card = k := by simp [J]; omega
  have hi : I.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hij : ∀ i ∈ I, ∀ j ∈ J, i < j := fun i hin j hj ↦
    (Finset.mem_range.mp hin).trans_le (Finset.mem_Ico.mp hj).1
  have hsep : Separated (𝓝[>] (0:ℝ)) (I∪J) (node n c) w := hU ▸ h
  have hn := eventually_all_nonzero hsep hij hi (fun τ ↦ (u τ).1) (fun τ ↦ (u τ).2)
    (by simpa only [Solves, hU, hJ] using hu)
  filter_upwards [hn, h.nonzero] with τ hp hnon
  intro i hin q
  rw [eval_mul, eval_pow, eval_X]
  exact mul_ne_zero (pow_ne_zero q (hnon i (Finset.mem_range.mpr hin)).1)
    (hp i (hU ▸ Finset.mem_range.mpr hin))

end Waterdrop.FixedNodeValues
