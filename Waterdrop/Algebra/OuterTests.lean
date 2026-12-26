module

public import Waterdrop.Algebra.CenteredMoments

/-! A finite, quantitative test for the injectivity of centered moment
equations. The largest outer interpolation value controls every inner
value, even for signed weights. -/

@[expose] public noncomputable section

namespace Waterdrop.OuterTests

open Polynomial Lagrange CenteredMoments
open scoped Polynomial BigOperators

variable {ι : Type*} [DecidableEq ι]

def divisorSum (I J : Finset ι) (a : ι → ℝ) : ℝ :=
  ∑ i ∈ I, (nodal J a).eval (a i)

def adjusted (I J : Finset ι) (a : ι → ℝ) (j : ι) : ℝ[X] :=
  Lagrange.basis J a j -
    C ((1+∑ i ∈ I, (Lagrange.basis J a j).eval (a i)) / divisorSum I J a) * nodal J a

theorem adjusted_outer (I J : Finset ι) (a : ι → ℝ) (ha : Set.InjOn a J)
    {j l : ι} (hj : j ∈ J) (hl : l ∈ J) :
    (adjusted I J a j).eval (a l) = if l = j then 1 else 0 := by
  rw [adjusted, eval_sub, eval_mul, eval_nodal_at_node hl, mul_zero, sub_zero]
  split_ifs with he
  · subst l; exact eval_basis_self ha hj
  · exact eval_basis_of_ne (Ne.symm he) hl

theorem adjusted_mean {I J : Finset ι} (hdis : Disjoint I J) (a : ι → ℝ)
    (ha : Set.InjOn a J) {j : ι} (hj : j ∈ J) (hn : divisorSum I J a ≠ 0) :
    ∑ i ∈ I ∪ J, (adjusted I J a j).eval (a i) = 0 := by
  rw [Finset.sum_union hdis]
  have hout : ∑ i ∈ J, (adjusted I J a j).eval (a i) = 1 := by
    rw [Finset.sum_congr rfl (fun i hi ↦ adjusted_outer I J a ha hj hi)]
    simp [hj]
  rw [hout]
  simp only [adjusted, eval_sub, eval_mul, eval_C, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold divisorSum at hn ⊢
  field_simp
  ring

theorem adjusted_degree (I J : Finset ι) (a : ι → ℝ) (ha : Set.InjOn a J)
    {j : ι} (hj : j ∈ J) : (adjusted I J a j).natDegree ≤ J.card := by
  unfold adjusted
  apply (natDegree_sub_le ..).trans
  apply max_le
  · rw [natDegree_basis ha hj]
    omega
  · simpa using (natDegree_mul_le (p := C _) (q := nodal J a))

def innerRow (I J : Finset ι) (a w : ι → ℝ) (j : ι) : ℝ :=
  ∑ i ∈ I, |(w i/w j) * (adjusted I J a j).eval (a i)| *
    ∑ l ∈ J, |(Lagrange.basis J a l).eval (a i)|

/-- This test uses only strict finite inequalities on the given inputs. -/
theorem nondegenerate_of_row_lt_one {I J : Finset ι} (hdis : Disjoint I J) (a w : ι → ℝ)
    (ha : Set.InjOn a J) (hn : divisorSum I J a ≠ 0) (hw : ∀ j ∈ J, w j ≠ 0)
    (hrow : ∀ j ∈ J, innerRow I J a w j < 1) : Nondegenerate (I ∪ J) a w J.card := by
  intro p hd hop
  by_cases hJ : J.Nonempty
  · have hU : (I ∪ J).Nonempty := hJ.mono Finset.subset_union_right
    let v := fun i ↦ w i * p.eval (a i)
    have hsol := (moments_iff_operator _ hU a w p (mean _ v) J.card).2 ⟨rfl, hop⟩
    have htest := ((moments_iff_centered _ hU a v (mean _ v) J.card).1 hsol).2
    obtain ⟨j, hj, hm⟩ := J.exists_max_image (fun i ↦ |p.eval (a i)|) hJ
    let M := |p.eval (a j)|
    have hM : ∀ l ∈ J, |p.eval (a l)| ≤ M := hm
    have bound (i : ι) : |p.eval (a i)| ≤
        (∑ l ∈ J, |(Lagrange.basis J a l).eval (a i)|)*M := by
      have interp := congrArg (Polynomial.eval (a i)) (eq_interpolate ha hd)
      simp only [interpolate, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum, eval_mul, eval_C] at interp
      rw [interp]
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hM l hl) (abs_nonneg _)
    have he := htest (adjusted I J a j) (adjusted_degree I J a ha hj)
      (adjusted_mean hdis a ha hj hn)
    have hout : ∑ l ∈ J, v l * (adjusted I J a j).eval (a l) = v j := by
      rw [Finset.sum_congr rfl (fun l hl ↦ congrArg (v l * ·) (adjusted_outer I J a ha hj hl))]
      simp [mul_ite, hj]
    rw [test, Finset.sum_union hdis, hout] at he
    have rowEq : p.eval (a j) =
        -∑ i ∈ I, ((w i/w j) * (adjusted I J a j).eval (a i)) * p.eval (a i) := by
      apply mul_left_cancel₀ (hw j hj)
      rw [mul_neg, Finset.mul_sum]
      have cancel (i : ι) : w j * (w i/w j*(adjusted I J a j).eval (a i)*p.eval (a i)) =
          v i*(adjusted I J a j).eval (a i) := by
        dsimp [v]; field_simp [hw j hj]
      simp_rw [cancel]
      change v j = _
      linarith
    have hh : M ≤ innerRow I J a w j * M := by
      change |p.eval (a j)| ≤ _
      rw [rowEq, abs_neg]
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      unfold innerRow
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)
    have hz : M = 0 := by
      have hm₀ : 0 ≤ M := abs_nonneg _
      by_contra h
      have hp := lt_of_le_of_ne hm₀ (Ne.symm h)
      exact (not_lt_of_ge hh) (by simpa using mul_lt_mul_of_pos_right (hrow j hj) hp)
    apply eq_zero_of_degree_lt_of_eval_index_eq_zero J ha hd
    intro l hl
    exact abs_nonpos_iff.mp (hz ▸ hM l hl)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ] at hd
    exact hd

end Waterdrop.OuterTests
