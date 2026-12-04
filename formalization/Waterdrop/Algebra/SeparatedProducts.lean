module

public import Waterdrop.Algebra.PowerOrder
public import Waterdrop.Algebra.SeparatedMoments

/-! Orders of nodal products and the adjacent exponent difference for a
finite geometric hierarchy. Indices start at zero. -/

@[expose] public noncomputable section

namespace Waterdrop.SeparatedProducts
open Finset Lagrange Filter
open scoped Topology

def scalePower (n i : ℕ) : ℤ := (n-i : ℕ)
def overlap (n i j : ℕ) : ℤ := min (scalePower n i) (scalePower n j)

def exponent (n L q : ℕ) (marked : Finset ℕ) (i : ℕ) : ℤ :=
  scalePower n i * ((q:ℤ)+1) - ((L:ℤ)+1)*(∑ j ∈ range n, overlap n i j)
    - ∑ j ∈ marked, overlap n i j

theorem node_order {n : ℕ} {c : ℕ → ℝ} {i : ℕ} (hc : c i ≠ 0) :
    HasPowerOrder (fun t => SeparatedMoments.node n c t i) (scalePower n i) := by
  have h := (HasPowerOrder.of_limit hc (tendsto_const_nhds (x := c i))).mul
    (HasPowerOrder.monomial (scalePower n i))
  simpa [scalePower,SeparatedMoments.node] using h

private theorem difference_of_lt {n i j : ℕ} {c : ℕ → ℝ} (hc : ∀ h<n, c h ≠ 0)
    (hij : i<j) (hj : j<n) :
    HasPowerOrder (fun t => SeparatedMoments.node n c t i - SeparatedMoments.node n c t j)
      (scalePower n j) := by
  exact (node_order (n := n) (hc j hj)).sub_of_ratio (SeparatedMoments.node_separation hc hij hj)

theorem difference_order {n i j : ℕ} {c : ℕ → ℝ} (hc : ∀ h<n, c h ≠ 0)
    (hi : i<n) (hj : j<n) (hne : i≠j) :
    HasPowerOrder (fun t => SeparatedMoments.node n c t i - SeparatedMoments.node n c t j)
      (overlap n i j) := by
  rcases lt_or_gt_of_ne hne with lt|gt
  · rw [overlap,min_eq_right (by unfold scalePower; omega)]
    exact difference_of_lt hc lt hj
  · rw [overlap,min_eq_left (by unfold scalePower; omega)]
    simpa only [neg_sub] using (difference_of_lt hc gt hi).neg

theorem erased_order {n i : ℕ} {c : ℕ → ℝ} (hc : ∀ h<n, c h ≠ 0)
    (hi : i<n) {J : Finset ℕ} (hJ : J ⊆ range n) :
    HasPowerOrder (fun t => (nodal (J.erase i) (SeparatedMoments.node n c t)).eval
      (SeparatedMoments.node n c t i)) (∑ j ∈ J.erase i, overlap n i j) := by
  simp only [eval_nodal]
  apply HasPowerOrder.prod
  intro j hj
  exact difference_order hc hi (mem_range.mp (hJ (mem_erase.mp hj).2)) (mem_erase.mp hj).1.symm

private theorem sum_step (n i : ℕ) (hi : i<n) (J : Finset ℕ) :
    (∑ j ∈ J, overlap n i j) - (∑ j ∈ J, overlap n (i+1) j) =
      ((J.filter (fun j => j ≤ i)).card : ℤ) := by
  have delta (j : ℕ) : overlap n i j - overlap n (i+1) j = if j ≤ i then 1 else 0 := by
    unfold overlap scalePower
    split_ifs <;> omega
  rw [← sum_sub_distrib]
  simp only [delta,← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- The difference counts all nodes up to and including index i, with one
additional copy for each marked node. -/
theorem exponent_gap {n i : ℕ} (L q : ℕ) (marked : Finset ℕ) (hi : i<n) :
    exponent n L q marked i - exponent n L q marked (i+1) =
      (q:ℤ)+1 - ((L:ℤ)+1)*(i+1) - (marked.filter (fun j => j ≤ i)).card := by
  have fil : (range n).filter (fun j => j ≤ i) = range (i+1) := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  have a := sum_step n i hi (range n)
  rw [fil,card_range,Nat.cast_add,Nat.cast_one] at a
  have b := sum_step n i hi marked
  have t : scalePower n i = scalePower n (i+1)+1 := by unfold scalePower; omega
  unfold exponent
  rw [t]
  linear_combination -((L:ℤ)+1)*a - b

theorem exponent_decreases {n L q i j : ℕ} (marked : Finset ℕ)
    (budget : (L+1)*n + marked.card ≤ q) (hij : i<j) (hj : j<n) :
    exponent n L q marked j < exponent n L q marked i := by
  have bound : ((L:ℤ)+1)*n + marked.card ≤ q := by exact_mod_cast budget
  have step (k : ℕ) (hk : k+1<n) : exponent n L q marked (k+1) < exponent n L q marked k := by
    have small : (k:ℤ)+1 ≤ n := by omega
    have mul := mul_le_mul_of_nonneg_left small (show 0≤(L:ℤ)+1 by positivity)
    have cnt := card_le_card (filter_subset (fun j => j ≤ k) marked)
    have gap := exponent_gap L q marked (i := k) (by omega : k<n)
    omega
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with less|rfl
    · exact (step j hj).trans (ih less (by omega))
    · exact step _ hj

end Waterdrop.SeparatedProducts
