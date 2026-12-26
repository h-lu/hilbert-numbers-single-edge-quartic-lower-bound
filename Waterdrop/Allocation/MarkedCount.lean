module

public import Waterdrop.Allocation.Integer

/-! Exact evaluation of the staggered marked-window sum in (4.3). -/

@[expose] public section
namespace Waterdrop.Allocation

theorem marked_add_two {n : ℕ} (hn : 1≤n) : marked (n+2)=marked n ++ [n+1] := by
  have same : (List.range n).filter (fun i => decide (2 ≤ i ∧ (n+2-i)%2=1))=marked n := by
    apply List.filter_congr
    intro i hi
    have lt := List.mem_range.mp hi
    simp only [decide_eq_decide]
    omega
  unfold marked at same ⊢
  rw [List.range_succ,List.range_succ,List.filter_append,List.filter_append,same]
  simp [show n+2-n=2 by omega,show n+2-(n+1)=1 by omega,show 2≤n+1 by omega]

theorem marked_sum_exact {n : ℕ} (hn : 2≤n) :
    4*((((marked n).map (·+2)).sum : ℕ):ℤ) =
      (n:ℤ)^2+4*n-(if n%2=0 then 12 else 5) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j ih _ =>
    rw [show 2+(j+2)=(2+j)+2 by omega,marked_add_two (by omega : 1≤2+j)]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
      add_zero,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at ih ⊢
    have parity : (2+j+2)%2=(2+j)%2 := by omega
    rw [parity]
    linarith only [ih]

end Waterdrop.Allocation
