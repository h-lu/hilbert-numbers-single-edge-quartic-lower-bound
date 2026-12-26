module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

/-! Finite prefix and suffix counts used when summing indexed window orders. -/

@[expose] public section
namespace Waterdrop.WindowSums
open Finset

def tailCount (S : Finset ℕ) (j : ℕ) : ℕ := (S.filter (j ≤ ·)).card

theorem prefix_tail (S : Finset ℕ) (j : ℕ) :
    (∑ i ∈ range j, if i ∈ S then 1 else 0) + tailCount S j = S.card := by
  have filter_eq : (range j).filter (· ∈ S) = S.filter (· < j) := by ext i; simp [and_comm]
  have cp := card_filter_add_card_filter_not (s := S) (p := fun i => i<j)
  simpa only [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_eq,tailCount,not_lt] using
    (show (S.filter (· < j)).card + (S.filter (j ≤ ·)).card = S.card by simpa using cp)

theorem sum_tailCount {n : ℕ} (S : Finset ℕ) (hs : S ⊆ range (n+1)) :
    ∑ j ∈ range (n+1), tailCount S j = ∑ i ∈ S, (i+1) := by
  have asSum (j : ℕ) : tailCount S j = ∑ i ∈ S, if j ≤ i then 1 else 0 := by
    simp [tailCount]
  simp_rw [asSum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have bound := mem_range.mp (hs hi)
  have eqn : (range (n+1)).filter (· ≤ i) = range (i+1) := by ext j; simp; omega
  simp only [← sum_filter,sum_const,smul_eq_mul,mul_one,eqn,card_range]

theorem tailCount_suffix {n k j : ℕ} (hj : j≤n) (hk : k≤n) :
    tailCount (Ico (n-k) n) j = min k (n-j) := by
  have eqn : (Ico (n-k) n).filter (j ≤ ·) = Ico (max (n-k) j) n := by
    ext i; simp only [mem_filter,mem_Ico,max_le_iff]; tauto
  rw [tailCount,eqn,Nat.card_Ico]
  omega

theorem twice_ranks (n : ℕ) :
    2 * (∑ j ∈ range n, (j:ℤ)) = (n:ℤ)*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,Nat.cast_succ]; linarith only [ih]

theorem twice_successor_ranks (n : ℕ) :
    2*(∑ j ∈ range n, ((j:ℤ)+1)) = (n:ℤ)*(n+1) := by
  rw [sum_add_distrib]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  linarith only [twice_ranks n]

theorem twice_suffix_cost {n k : ℕ} (hk : k≤n) :
    2*(∑ j ∈ range (n+1), (min k (n-j):ℕ)) = (k:ℤ)*(2*n-k+1) := by
  let S := Ico (n-k) n
  have hs : S ⊆ range (n+1) := fun i hi => mem_range.mpr (by have := (mem_Ico.mp hi).2; omega)
  have eqn : (∑ j ∈ range (n+1), min k (n-j)) = ∑ i ∈ S, (i+1) :=
    (sum_congr rfl (fun j hj => (tailCount_suffix (Nat.le_of_lt_succ (mem_range.mp hj)) hk).symm)).trans
      (sum_tailCount S hs)
  rw [eqn,Nat.cast_sum]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show S = Ico (n-k) n from rfl,sum_Ico_eq_sub _ (Nat.sub_le n k)]
  have smaller := twice_successor_ranks (n-k)
  rw [Nat.cast_sub hk] at smaller
  linarith only [twice_successor_ranks n,smaller]

end Waterdrop.WindowSums
