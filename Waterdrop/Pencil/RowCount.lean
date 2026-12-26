module

public import Waterdrop.Allocation.WindowSums
public import Waterdrop.Pencil.WindowEnds

/-! General count of the actual positive zero/pole orders in (4.1).
A zero-based spatial label i is the manuscript's marked index i+1. -/

@[expose] public section
namespace Waterdrop.Pencil
open Finset WindowSums

def poleIndicator (n j : ℕ) := if windowEnd n j = .pole then 1 else 0

/-- d_h in a zero window and d_h+1-l_h in a pole window use the same
prefix of length j, with a two-unit increment at a pole end. -/
theorem windowOrder_prefix {n L k q j : ℕ} (hn : 0<n) (hj : j≤n)
    (budget : ∑ i ∈ range n, multiplicity n L k i ≤ q) :
    windowOrder n L k q j + ∑ i ∈ range j, multiplicity n L k i = q+2*poleIndicator n j := by
  let h := largestActive n j
  let m := multiplicity n L k
  have bound : ∑ i ∈ range j, m i ≤ q :=
    (sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun _ _ _ => Nat.zero_le _)).trans budget
  have loc := windowEnd_index hn hj
  change (windowEnd n j).window h = j at loc
  unfold windowOrder poleIndicator
  change (windowEnd n j).order (residueOrder n L k h) (ResidueScales.d q h m) + _ = _
  cases b : windowEnd n j with
  | zero =>
    have eqn : h=j := by simpa [b,ReadoutEnd.window] using loc
    rw [eqn]
    simp only [ReadoutEnd.order,ite_true,ResidueScales.d,reduceCtorEq,ite_false,mul_zero,add_zero]
    exact Nat.sub_add_cancel bound
  | pole =>
    have eqn : j=h+1 := by simpa [b,ReadoutEnd.window] using loc.symm
    rw [eqn,sum_range_succ] at bound
    rw [eqn,sum_range_succ]
    simp only [ReadoutEnd.order,reduceCtorEq,ite_false,ResidueScales.d,ite_true,mul_one]
    change (q-∑ i ∈ range h, m i)+1-residueOrder n L k h +
      ((∑ i ∈ range h, m i) + m h) = q+2
    have central : m h=residueOrder n L k h+1 := rfl
    omega

private theorem prefix_multiplicity (n k j : ℕ) {L : ℕ} (hL : 0<L) :
    (∑ i ∈ range j, multiplicity n L k i) + (∑ i ∈ range j, nodeIndicator (suffixNodes n k) i) =
      (L+1)*j + ∑ i ∈ range j, nodeIndicator (markedNodes n) i := by
  have atNode (i : ℕ) : multiplicity n L k i + nodeIndicator (suffixNodes n k) i =
      (L+1) + nodeIndicator (markedNodes n) i := by
    unfold multiplicity residueOrder nodeIndicator; split_ifs <;> omega
  rw [← sum_add_distrib]; simp only [atNode,sum_add_distrib,sum_const,card_range,smul_eq_mul,Nat.mul_comm]
  ring

/-- Per-window formula on p. 6. Moving the suffix cost and the window
index to the left keeps all subtractions within natural-number budgets. -/
theorem windowOrder_accounting {n L k qStar j : ℕ} (hn : 0<n) (hL : 0<L)
    (hk : k≤n) (room : n+k≤qStar) (hj : j≤n) :
    windowOrder n L k (numeratorDegree n L qStar-k) j + j + min k (n-j) =
      qStar + L*(n-j) + tailCount (markedNodes n) j + 2*poleIndicator n j := by
  let Q := numeratorDegree n L qStar
  have budget := (multiplicity_budget n L k).trans (monomial_budget (L := L) room)
  have order := windowOrder_prefix hn hj budget
  have pref := prefix_multiplicity n k j hL
  have marks := prefix_tail (markedNodes n) j
  have suffix := prefix_tail (suffixNodes n k) j
  change (∑ i ∈ range j, nodeIndicator _ i) + _ = _ at marks suffix
  have cost : tailCount (suffixNodes n k) j = min k (n-j) := tailCount_suffix hj hk
  have len : (suffixNodes n k).card = k := by simp [suffixNodes]; omega
  have prod : L*(n-j)+L*j = L*n := by rw [← Nat.mul_add,Nat.sub_add_cancel hj]
  rw [Nat.add_mul,one_mul] at pref
  have total : numeratorDegree n L qStar = qStar+L*n+(markedNodes n).card := by
    rw [numeratorDegree,markedNodes_card]
  omega

private theorem sum_poleIndicator (n : ℕ) :
    ∑ j ∈ range (n+1), poleIndicator n j = (markedNodes n).card+1 := by
  have term (j : ℕ) (hj : j ∈ range n) : poleIndicator n j = if j ∈ markedNodes n then 1 else 0 := by
    by_cases e : j+1 ∈ Allocation.marked n <;> simp [poleIndicator,windowEnd,mem_range.mp hj,markedNodes,hj,e]
  have sub : markedNodes n ⊆ range n := filter_subset ..
  rw [sum_range_succ,sum_congr rfl term]
  simp [poleIndicator,windowEnd,Finset.inter_eq_right.mpr sub]

private theorem sum_marked_gain (n : ℕ) :
    (∑ j ∈ range (n+1), tailCount (markedNodes n) j) + 2*(markedNodes n).card =
      ((Allocation.marked n).map (· + 2)).sum := by
  have sub : markedNodes n ⊆ range n := filter_subset ..
  rw [sum_tailCount _ (sub.trans (range_mono (Nat.le_succ n)))]
  have nodup : (Allocation.marked n).Nodup := (List.nodup_range ..).filter _
  rw [← List.sum_toFinset _ nodup,← markedNodes_image,Finset.sum_image Nat.succ_injective.injOn]
  rw [show 2*(markedNodes n).card = ∑ _i ∈ markedNodes n, 2 by simp [Nat.mul_comm],← sum_add_distrib]

/-- The sum over all n+1 windows, including the last pole. The divisions
in the integer formula are exact triangular numbers. -/
theorem sum_windowOrder {n L k qStar : ℕ} (hn : 0<n) (hL : 0<L) (hk : k≤n) (room : n+k≤qStar) :
    (∑ j ∈ range (n+1), (windowOrder n L k (numeratorDegree n L qStar-k) j:ℤ)) =
      (n:ℤ)*qStar - (n:ℤ)*(n-1)/2 + qStar-n+2 + (((Allocation.marked n).map (·+2)).sum:ℕ) +
      (L:ℤ)*n*(n+1)/2 - (k:ℤ)*(2*n-k+1)/2 := by
  let ord := windowOrder n L k (numeratorDegree n L qStar-k)
  let tri := ∑ j ∈ range n, (j:ℤ)
  let ranks := ∑ j ∈ range (n+1), (j:ℤ)
  let loss : ℤ := ((∑ j ∈ range (n+1), min k (n-j)) : ℕ)
  have term (j : ℕ) (hj : j ∈ range (n+1)) :
      ((ord j:ℤ)+j+min k (n-j:ℕ)) =
      (qStar:ℤ) + (L:ℤ)*((n:ℤ)-j) + tailCount (markedNodes n) j + 2*poleIndicator n j := by
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    have e := congrArg (Nat.cast : ℕ → ℤ) (windowOrder_accounting hn hL hk room le)
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_min,Nat.cast_sub le,ord] using e
  have eqn := sum_congr (s₁ := range (n+1)) rfl term
  simp only [sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,sum_const,card_range,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← Nat.cast_sum,sum_poleIndicator] at eqn
  have gains := congrArg (Nat.cast : ℕ → ℤ) (sum_marked_gain n)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at gains eqn
  have t₂ : 2*tri = (n:ℤ)*(n-1) := twice_ranks n
  have r₂ : 2*ranks = (n:ℤ)*(n+1) := by
    have e := twice_ranks (n+1)
    simpa [Nat.cast_add,mul_comm] using e
  have a₂ : (L:ℤ)*n*(n+1) = 2*((L:ℤ)*ranks) := by linear_combination -(L:ℤ)*r₂
  have k₂ : (k:ℤ)*(2*n-k+1) = 2*loss := by
    exact (twice_suffix_cost hk).symm
  have add : ranks = tri+n := sum_range_succ ..
  have rt : (n:ℤ)*(n-1)/2=tri := by omega
  have at' : (L:ℤ)*n*(n+1)/2=(L:ℤ)*ranks := by omega
  have kt : (k:ℤ)*(2*n-k+1)/2=loss := by omega
  rw [rt,at',kt]
  rw [Nat.cast_sum] at eqn
  change (∑ j ∈ range (n+1), (ord j:ℤ)) + ranks + loss = _ at eqn
  change _ = _ - tri + _ - _ + 2 + _ + _ - loss
  linear_combination eqn + gains - (L:ℤ)*r₂ - add

/-- Equation (4.3) specializes without truncating any signed allocation budget. -/
theorem admissible_windowOrder_sum {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let k := A.k.toNat
    let Q := numeratorDegree n rule.order A.qStar.toNat
    ∑ j ∈ range (n+1), (windowOrder n rule.order k (Q-k) j : ℤ) = Allocation.rowCount A rule := by
  let A := Allocation.parameters D m r rule
  have tests := of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  obtain ⟨_,_,_,_,hn,hk,hq,_⟩ := tests
  change 2 ≤ A.n at hn
  change A.k ≤ A.n-2 at hk
  change A.k ≤ A.q-A.n at hq
  have nonneg : 0 ≤ A.k := by dsimp [A,Allocation.parameters]; split <;> omega
  have star : A.q ≤ A.qStar := by dsimp [A,Allocation.parameters]; split <;> omega
  have pos : 0 < rule.order := by cases rule <;> decide
  have count := sum_windowOrder (n := A.n.toNat) (k := A.k.toNat) (qStar := A.qStar.toNat)
    (by omega) pos (by omega) (by omega)
  have nz : (A.n.toNat : ℤ) = A.n := Int.toNat_of_nonneg (by omega)
  have kz : (A.k.toNat : ℤ) = A.k := Int.toNat_of_nonneg nonneg
  have qz : (A.qStar.toNat : ℤ) = A.qStar := Int.toNat_of_nonneg (by omega)
  simpa only [nz,kz,qz,Allocation.rowCount] using count

/-- All the dependent crossing labels have the signed cardinality (4.3). -/
theorem admissible_crossing_card {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let k := A.k.toNat
    let Q := numeratorDegree n rule.order A.qStar.toNat
    (Fintype.card ((j : Fin (n+1)) × Fin (windowOrder n rule.order k (Q-k) j)) : ℤ) =
      Allocation.rowCount A rule := by
  dsimp only
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_eq_sum_range,Nat.cast_sum]
  exact admissible_windowOrder_sum ok

end Waterdrop.Pencil
