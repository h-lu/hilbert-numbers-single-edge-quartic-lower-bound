module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic

/-! The speed exponents of Appendix D.3. Each row retains its longest
even prefix. The final pure power is appended once after the prefixes. -/

@[expose] public section
namespace Waterdrop.SpeedPowers
open Finset

def width (m k : ℕ) := 2*(min m k / 2)
def row (m r j : ℕ) := (List.range (width m (r-j))).map (fun a => m*j+a)

def rowsBefore (m r : ℕ) : ℕ → List ℕ
  | 0 => []
  | b+1 => rowsBefore m r b ++ row m r b

def powers (m r : ℕ) := rowsBefore m r (r-1) ++ [m*(r-1)]

theorem width_le (m k : ℕ) : width m k ≤ min m k := by dsimp [width]; omega

theorem row_mem {m r j e : ℕ} :
    e ∈ row m r j ↔ ∃ a < width m (r-j), m*j+a=e := by simp [row]

theorem prefix_mem {m r b e : ℕ} :
    e ∈ rowsBefore m r b ↔ ∃ j<b, ∃ a < width m (r-j), m*j+a=e := by
  induction b with
  | zero => simp [rowsBefore]
  | succ b ih =>
    rw [rowsBefore,List.mem_append,ih,row_mem]
    constructor
    · rintro (⟨j,hj,rest⟩|rest)
      · exact ⟨j,by omega,rest⟩
      · exact ⟨b,by omega,rest⟩
    · rintro ⟨j,hj,rest⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
      · exact Or.inl ⟨j,lt,rest⟩
      · exact Or.inr rest

theorem prefix_lt {m r b e : ℕ} (mem : e ∈ rowsBefore m r b) : e < m*b := by
  obtain ⟨j,hj,a,ha,rfl⟩ := prefix_mem.mp mem
  have am := ha.trans_le ((width_le ..).trans (min_le_left ..))
  calc
    _ < m*j+m := Nat.add_lt_add_left am _
    _ = m*(j+1) := (Nat.mul_succ ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hj

theorem sorted (m r : ℕ) : (powers m r).Pairwise (· < ·) := by
  have ordered (b : ℕ) : (rowsBefore m r b).Pairwise (· < ·) := by
    induction b with
    | zero => simp [rowsBefore]
    | succ b ih =>
      rw [rowsBefore,List.pairwise_append]
      refine ⟨ih,?_,?_⟩
      · exact List.pairwise_lt_range.map _ (fun _ _ h => Nat.add_lt_add_left h _)
      · intro x hx y hy
        obtain ⟨a,_,rfl⟩ := row_mem.mp hy
        exact (prefix_lt hx).trans_le (Nat.le_add_right ..)
  exact List.pairwise_append.mpr ⟨ordered _,by simp,fun _ hx _ hy => (List.mem_singleton.mp hy) ▸ prefix_lt hx⟩

theorem length_prefix (m r b : ℕ) :
    (rowsBefore m r b).length = ∑ j ∈ range b, width m (r-j) := by
  induction b with
  | zero => simp [rowsBefore]
  | succ b ih => simp [rowsBefore,ih,sum_range_succ,row]

private theorem twice_halves (h : ℕ) :
    ∑ i ∈ range (2*h), 2*((i+1)/2) = 2*h^2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ,show 2*h+2=2*h+1+1 by omega,sum_range_succ,sum_range_succ,ih]
    rw [show (2*h+1+1)/2=h+1 by omega,show (2*h+1)/2=h by omega]
    ring

private theorem length_full (m r : ℕ) (even : Even m) (hr : m≤r) :
    (rowsBefore m r r).length = m*r-m^2/2 := by
  obtain ⟨h,hh⟩ := even
  have mh : m=2*h := by omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hr
  have sum (k : ℕ) : ∑ i ∈ range (m+k), width m (i+1) = 2*h^2+m*k := by
    induction k with
    | zero =>
      simp only [Nat.add_zero,Nat.mul_zero]
      rw [show (∑ i ∈ range m, width m (i+1)) = ∑ i ∈ range m, 2*((i+1)/2) from by
        apply sum_congr rfl
        intro i hi
        rw [width,min_eq_right (mem_range.mp hi)]]
      exact mh ▸ twice_halves h
    | succ k ih =>
      rw [Nat.add_succ,sum_range_succ,ih,width,min_eq_left (by omega),show 2*(m/2)=m by omega,Nat.mul_succ]
      omega
  rw [length_prefix]
  have reflected := sum_range_reflect (fun i => width m (i+1)) (m+v)
  have rev : ∀ i ∈ range (m+v), (m+v-1-i)+1=m+v-i := fun i hi => by have := mem_range.mp hi; omega
  rw [← sum_congr rfl (fun i hi => congrArg (width m) (rev i hi)),reflected,sum]
  rw [mh,show (2*h)^2/2=2*h^2 by rw [mul_pow]; omega]
  have iden : 2*h*(2*h+v)=2*h^2+2*h^2+2*h*v := by ring
  omega

theorem length_powers {m r : ℕ} (hm : 2≤m) (even : Even m) (hr : m≤r) :
    (powers m r).length = (m*r-m^2/2)+1 := by
  have full := length_full m r even hr
  have pred : r-1+1=r := by omega
  have eqn : rowsBefore m r r = rowsBefore m r (r-1) := by
    conv_lhs => arg 3; rw [← pred]
    rw [rowsBefore]
    simp [row,width,show r-(r-1)=1 by omega,min_eq_right (by omega : 1≤m)]
  simpa [powers,← eqn] using full

private theorem prefix_even (m r b : ℕ) : (rowsBefore m r b).length % 2=0 := by
  induction b with
  | zero => simp [rowsBefore]
  | succ b ih => simp [rowsBefore,row,width,Nat.add_mod,ih]

theorem alternating {m : ℕ} (even : Even m) (r : ℕ) (i : ℕ) (hi : i<(powers m r).length) :
    (powers m r)[i]%2=i%2 := by
  have mp := Nat.even_iff.mp even
  have inside (b i : ℕ) (hi : i<(rowsBefore m r b).length) : (rowsBefore m r b)[i]%2=i%2 := by
    induction b generalizing i with
    | zero => simp [rowsBefore] at hi
    | succ b ih =>
      simp only [rowsBefore,List.length_append] at hi
      by_cases h : i < (rowsBefore m r b).length
      · simpa only [rowsBefore,List.getElem_append_left h] using ih i h
      · simp only [rowsBefore,List.getElem_append_right (Nat.le_of_not_gt h),row,List.getElem_map,List.getElem_range]
        have := prefix_even m r b
        have zero : (m*b)%2=0 := by simp [Nat.mul_mod,mp]
        omega
  by_cases h : i < (rowsBefore m r (r-1)).length
  · simpa only [powers,List.getElem_append_left h] using inside _ i h
  · have eqn : i=(rowsBefore m r (r-1)).length := by simp [powers] at hi; omega
    subst i
    simp [powers,List.getElem_append_right, Nat.mul_mod,mp,prefix_even]

/-- The representative z^a Y^j fits the spatial budget r−1, including
the final pure Y power. -/
theorem planar_budget {m r e : ℕ} (hm : 0<m) (hr : 0<r) (mem : e ∈ powers m r) :
    ∃ a j : ℕ, a<m ∧ a+j≤r-1 ∧ e=a+m*j := by
  rcases List.mem_append.mp mem with body|last
  · obtain ⟨j,hj,a,ha,rfl⟩ := prefix_mem.mp body
    have aw := ha.trans_le (width_le ..)
    exact ⟨a,j,aw.trans_le (min_le_left ..),by have := aw.trans_le (min_le_right ..); omega,Nat.add_comm ..⟩
  · exact ⟨0,r-1,hm,by simp,by simpa only [Nat.zero_add] using List.mem_singleton.mp last⟩

end Waterdrop.SpeedPowers
