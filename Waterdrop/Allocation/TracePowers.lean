module

public import Waterdrop.Allocation.Integer
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Nat

/-! The distinct trace powers in Lemma D.1 and their exact number (5.1).
The rows are residue classes modulo m. Each gap is counted once. -/

@[expose] public section
namespace Waterdrop.TracePowers
open Finset Allocation

def levels (m d P a : ℕ) : Finset ℕ :=
  if a+1=m then range (P+1) else
    range (P-a+1) ∪ Ico (max d (P-a+1)) (d+(P-a))

theorem mem_levels {m d P a j : ℕ} :
    j ∈ levels m d P a ↔
      (a+1=m ∧ j≤P) ∨ (a+1≠m ∧ (j≤P-a ∨ (d≤j ∧ j<d+(P-a)))) := by
  simp only [levels]
  split_ifs <;> simp_all [Finset.mem_range,Finset.mem_Ico] ; omega

def indices (m d P : ℕ) : Finset (ℕ × ℕ) :=
  (range m).biUnion (fun a => (levels m d P a).image (fun j => (a,j)))

theorem mem_indices {m d P a j : ℕ} :
    (a,j) ∈ indices m d P ↔ a<m ∧ j ∈ levels m d P a := by
  simp [indices]

def exponent (m : ℕ) (i : ℕ × ℕ) := i.1+m*i.2

theorem exponent_injective {m d P : ℕ} : Function.Injective
    (fun i : indices m d P => exponent m i.1) := by
  rintro ⟨⟨a,j⟩,hi⟩ ⟨⟨c,k⟩,hk⟩ eqn
  obtain ⟨ha,_⟩ := mem_indices.mp hi
  obtain ⟨hc,_⟩ := mem_indices.mp hk
  change a+m*j=c+m*k at eqn
  have he : a=c := by simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] using congrArg (· % m) eqn
  subst c
  have hjk := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt ha) (Nat.add_left_cancel eqn)
  simp [hjk]

private theorem twice_gaps (n : ℕ) {q : ℤ} (hq : 0 ≤ q) :
    2*(∑ i ∈ range n, max ((i:ℤ)-q) 0) =
      max ((n:ℤ)-1-q) 0*(max ((n:ℤ)-1-q) 0+1) := by
  induction n with
  | zero => simp only [Nat.cast_zero,range_zero,sum_empty,mul_zero]; rw [max_eq_right (by omega : (0:ℤ)-1-q ≤ 0), zero_mul]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    by_cases h : (n:ℤ) ≤ q
    · rw [max_eq_right (by omega : (n:ℤ)-q ≤ 0),max_eq_right (by omega : (n:ℤ)-1-q ≤ 0),
        max_eq_right (by omega : (n:ℤ)+1-1-q ≤ 0)]
      ring
    · rw [max_eq_left (by omega : 0 ≤ (n:ℤ)-q),max_eq_left (by omega : 0 ≤ (n:ℤ)-1-q),
        max_eq_left (by omega : 0 ≤ (n:ℤ)+1-1-q)]
      ring

private theorem levels_size {m d P a : ℕ} (ha : a+1<m) (hp : m≤P+1) (hd : 0<d) :
    ((levels m d P a).card:ℤ) = P-a+d-max ((a:ℤ)+d-P-1) 0 := by
  have dis : Disjoint (range (P-a+1)) (Ico (max d (P-a+1)) (d+(P-a))) := by
    apply Finset.disjoint_left.mpr
    intro j h₁ h₂
    simp only [mem_range,mem_Ico] at h₁ h₂
    omega
  rw [levels,ite_eq_right (by omega),card_union_of_disjoint dis,card_range,Nat.card_Ico]
  omega

/-- The raw arithmetic form, before specializing the two positivity classes. -/
theorem twice_card {m d P : ℕ} (hm : 2 ≤ m) (hp : m≤P+1) (hd : 0<d) (hD : d≤m) :
    let t := max ((m:ℤ)+d-P-3) 0
    2*((indices m d P).card:ℤ) =
      2*((P:ℤ)+1)+2*((m:ℤ)-1)*((P:ℤ)+d)-((m:ℤ)-1)*((m:ℤ)-2)-t*(t+1) := by
  have size : (indices m d P).card = ∑ a ∈ range m, (levels m d P a).card := by
    rw [indices,card_biUnion]
    · apply sum_congr rfl
      intro i _
      exact card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    · intro a _ c _ ne
      apply disjoint_left.mpr
      rintro x hx hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      obtain ⟨k,_,eq⟩ := mem_image.mp hy
      exact ne (congrArg Prod.fst eq).symm
  let n := m-1
  have succ : n+1=m := by dsimp [n]; omega
  have nv : (n:ℤ)=(m:ℤ)-1 := by dsimp [n]; omega
  have last : (levels m d P n).card = P+1 := by simp [levels,succ]
  have eqn : (∑ a ∈ range n, ((levels m d P a).card:ℤ)) =
      ∑ a ∈ range n, (((P:ℤ)+d)-(a:ℤ)-max ((a:ℤ)-((P:ℤ)+1-d)) 0) := by
    refine sum_congr rfl fun a ha => ?_
    rw [levels_size (by have := mem_range.mp ha; omega) hp hd]
    congr 1 <;> omega
  have tri := Finset.sum_range_id_mul_two n
  have tri' : (∑ a ∈ range n, (a:ℤ))*2=(n:ℤ)*((n:ℤ)-1) := by
    have cast := congrArg (fun v : ℕ => (v:ℤ)) tri
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at cast
    exact cast
  have gap := twice_gaps n (q := (P:ℤ)+1-d) (by omega)
  have tEq : (n:ℤ)-1-((P:ℤ)+1-d) = (m:ℤ)+d-P-3 := by omega
  rw [tEq] at gap
  rw [size,show range m = range (n+1) from congrArg range succ.symm,sum_range_succ]
  simp only [last,Nat.cast_add,Nat.cast_sum,Nat.cast_one,eqn,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [nv] at tri' ⊢
  linarith only [tri',gap]

theorem card_eq_traceBudget {m P : ℕ} (hm : 2≤m) (hp : m≤P+1) (r : Region) :
    ((indices m ((m:ℤ)+1-r.nu).toNat P).card:ℤ) = traceBudget m r P := by
  let d := ((m:ℤ)+1-r.nu).toNat
  have nu : r.nu=1 ∨ r.nu=2 := by cases r <;> decide
  have de : (d:ℤ)=(m:ℤ)+1-r.nu := by dsimp [d]; omega
  have h := twice_card (d := d) hm hp (by omega) (by omega)
  dsimp only at h
  rw [de] at h
  change ((indices m d P).card:ℤ) = _
  unfold traceBudget
  dsimp only
  let t := max ((m:ℤ)+((m:ℤ)+1-r.nu)-P-3) 0
  change _ = _+ (m:ℤ)*((m:ℤ)-1)/2+_+_ - t*(t+1)/2
  change 2*((indices m d P).card:ℤ) = _-t*(t+1) at h
  have even₁ : 2 ∣ (m:ℤ)*((m:ℤ)-1) := by
    have h := Finset.sum_range_id_mul_two m
    use (∑ i ∈ range m, (i:ℤ))
    have cast := congrArg (fun n : ℕ => (n:ℤ)) h
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at cast
    linarith
  have even₂ : 2 ∣ t*(t+1) := by
    rcases Int.emod_two_eq_zero_or_one t with ht|ht
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero ht) _
    · exact dvd_mul_of_dvd_right (by omega : (2:ℤ) ∣ t+1) _
  have h₁ := Int.ediv_mul_cancel even₁
  have h₂ := Int.ediv_mul_cancel even₂
  nlinarith only [h,h₁,h₂]

end Waterdrop.TracePowers
