module

public import Waterdrop.Pencil.ResidueNormalization

/-! Growth of the real normalization in (4.1). Comparing adjacent
labels cancels the entire common outer product. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Finset Filter SeparatedProducts
open scoped Topology

def scaleGap (n L k q h : ℕ) := q+1-∑ i ∈ range (h+1), multiplicity n L k i

private theorem prefix_le {n L k h : ℕ} (hh : h<n) :
    (∑ i ∈ range (h+1), multiplicity n L k i) ≤ ∑ i ∈ range n, multiplicity n L k i :=
  sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun _ _ _ => Nat.zero_le _)

theorem scaleGap_pos {n L k q h : ℕ} (hh : h<n)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q) : 0 < scaleGap n L k q h := by
  have b := (prefix_le (L := L) (k := k) hh).trans budget
  unfold scaleGap
  omega

theorem scaleGap_eq {n L k q h : ℕ} (hh : h<n)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q) :
    scaleGap n L k q h = ResidueScales.d q h (multiplicity n L k) - residueOrder n L k h := by
  unfold scaleGap ResidueScales.d
  rw [sum_range_succ,multiplicity]
  have b := (prefix_le (L := L) (k := k) hh).trans budget
  rw [sum_range_succ,multiplicity] at b
  omega

def scaleExponent (n L k q h : ℕ) : ℤ :=
  scalePower n h * ((q:ℤ)+1) - ∑ i ∈ range n, overlap n h i * multiplicity n L k i

theorem scaleExponent_gap {n L k q h : ℕ} (hh : h<n)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q) :
    scaleExponent n L k q h - scaleExponent n L k q (h+1) = scaleGap n L k q h := by
  let m := multiplicity n L k
  have p : scalePower n h = scalePower n (h+1)+1 := by unfold scalePower; omega
  have dx (i : ℕ) : (overlap n h i-overlap n (h+1) i)*(m i:ℤ) =
      if i≤h then (m i:ℤ) else 0 := by
    have e : overlap n h i-overlap n (h+1) i = (if i≤h then 1 else 0) := by
      unfold overlap scalePower; split_ifs <;> omega
    rw [e]; split_ifs <;> simp
  have filt : (range n).filter (· ≤ h) = range (h+1) := by ext i; simp; omega
  have sub : (∑ i ∈ range n, overlap n h i*(m i:ℤ)) -
      (∑ i ∈ range n, overlap n (h+1) i*(m i:ℤ)) = ∑ i ∈ range (h+1), (m i:ℤ) := by
    rw [← sum_sub_distrib]; simp_rw [← sub_mul,dx]; rw [← sum_filter,filt]
  have bd := (prefix_le (L := L) (k := k) hh).trans budget
  unfold scaleExponent scaleGap
  rw [p,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  linear_combination -sub

/-- The normalization itself has the overlap exponent in Appendix B,
including its nonzero (possibly negative) leading coefficient. -/
theorem residueScale_order {n L k q h : ℕ} (hh : h<n)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q) :
    HasPowerOrder (residueScale n L k q h) (scaleExponent n L k q h) := by
  let m := multiplicity n L k
  let g := scaleGap n L k q h
  have num : HasPowerOrder (fun τ : ℝ => (τ^(n-h))^g) (scalePower n h*(g:ℤ)) := by
    simpa [scalePower] using (HasPowerOrder.monomial (scalePower n h)).pow g
  have den := HasPowerOrder.prod (Ico (h+1) n)
    (fun i τ => (-(nodeSign n (i+1)*τ^(n-i)))^m i) (fun i => scalePower n i * (m i:ℤ))
    (fun i _ => ((node_order (n := n) (c := fun j => nodeSign n (j+1)) (nodeSign_ne n (i+1))).neg).pow (m i))
  have split : ∑ i ∈ range n, overlap n h i * (m i:ℤ) =
      scalePower n h * (∑ i ∈ range (h+1), (m i:ℤ)) + ∑ i ∈ Ico (h+1) n, scalePower n i*(m i:ℤ) := by
    rw [← sum_range_add_sum_Ico (fun i => overlap n h i*(m i:ℤ)) (by omega : h+1≤n),mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [overlap,min_eq_left (by unfold scalePower; omega)]
    · apply sum_congr rfl
      intro i hi
      have := (mem_Ico.mp hi).1
      rw [overlap,min_eq_right (by unfold scalePower; omega)]
  have eqg : (g:ℤ) = (q:ℤ)+1-∑ i ∈ range (h+1), (m i:ℤ) := by
    have bd := (prefix_le (L := L) (k := k) hh).trans budget
    dsimp [g,scaleGap,m]; rw [Nat.cast_sub (by omega),Nat.cast_sum,Nat.cast_add,Nat.cast_one]
  have ex : scaleExponent n L k q h =
      scalePower n h * (g:ℤ) - ∑ i ∈ Ico (h+1) n, scalePower n i*(m i:ℤ) := by
    change _ - ∑ i ∈ range n, overlap n h i*(m i:ℤ) = _
    rw [split,eqg]; ring
  rw [ex]
  apply (num.div den).congr
  exact .of_forall fun τ => by rw [residueScale,ResidueScales.rho,← scaleGap_eq hh budget]

/-- With the manuscript's Q', removing the k suffix factors gives the
lower bound q⋆−n+1 for every adjacent gap. -/
theorem allocation_gap_bound {n L k qStar h : ℕ} (hh : h<n) (hL : 0<L) (hk : k≤n) (room : n+k≤qStar) :
    qStar-n+1 ≤ scaleGap n L k (numeratorDegree n L qStar-k) h := by
  have hJ : suffixNodes n k ⊆ range n := fun i hi => mem_range.mpr (mem_Ico.mp hi).2
  have hM : markedNodes n ⊆ range n := filter_subset ..
  have count (S : Finset ℕ) (hs : S ⊆ range n) :
      ∑ i ∈ range n, nodeIndicator S i = S.card := by simp [nodeIndicator,Finset.inter_eq_right.mpr hs]
  have total : (∑ i ∈ range n, multiplicity n L k i) + (suffixNodes n k).card =
      (L+1)*n + (markedNodes n).card := by
    rw [← count _ hJ,← sum_add_distrib,← count _ hM]
    have entry (i : ℕ) : multiplicity n L k i + nodeIndicator (suffixNodes n k) i =
        (L+1) + nodeIndicator (markedNodes n) i := by
      unfold multiplicity residueOrder nodeIndicator
      split_ifs <;> omega
    simp only [entry,sum_add_distrib,sum_const,card_range,smul_eq_mul,Nat.mul_comm]
    ring
  have cnt : (suffixNodes n k).card = k := by simp [suffixNodes]; omega
  have p := prefix_le (L := L) (k := k) hh
  have base := markedNodes_card n
  rw [cnt,Nat.add_mul,one_mul] at total
  unfold scaleGap numeratorDegree
  omega

/-- Exact signed quotient. In particular a marked intermediate scale costs
the same exponent gap even when it contributes no upper residue. -/
theorem residueScale_adjacent {n L k q h : ℕ} (hh : h+1<n)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q) {τ : ℝ} (ht : τ ≠ 0) :
    residueScale n L k q h τ / residueScale n L k q (h+1) τ =
      τ^(scaleGap n L k q h) / (-nodeSign n (h+2))^(multiplicity n L k (h+1)) := by
  let m := multiplicity n L k
  let a := fun i => -(nodeSign n (i+1)*τ^(n-i))
  let A := ∏ i ∈ Ico (h+1+1) n, a i^m i
  have hnA : A ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero (nodeSign_ne n (i+1)) (pow_ne_zero _ ht)))
  have g := scaleGap_eq (L := L) (k := k) (q := q) (show h<n by omega) budget
  have g' := scaleGap_eq (L := L) (k := k) (q := q) hh budget
  let r := scaleGap n L k q h
  let r' := scaleGap n L k q (h+1)
  have gap : r = m (h+1)+r' := by
    dsimp [r,r',scaleGap,m]
    rw [sum_range_succ (multiplicity n L k) (h+1)]
    have bd := (prefix_le (L := L) (k := k) hh).trans budget
    rw [sum_range_succ (multiplicity n L k) (h+1)] at bd
    omega
  have power : (τ^(n-h))^r = τ^r * ((τ^(n-(h+1)))^(m (h+1)) * (τ^(n-(h+1)))^r') := by
    conv_lhs => rw [show n-h=1+(n-(h+1)) by omega,pow_add,pow_one,mul_pow]
    rw [← pow_add,← gap]
  unfold residueScale ResidueScales.rho
  rw [← g,← g']
  change (τ^(n-h))^r / (∏ i ∈ Ico (h+1) n, a i^m i) / ((τ^(n-(h+1)))^r'/A) = _
  rw [prod_eq_prod_Ico_succ_bot hh,power]
  change _ / ((-(nodeSign n (h+2)*τ^(n-(h+1))))^m (h+1)*A) / _ = _
  rw [← neg_mul,mul_pow]
  field_simp [hnA,ht,nodeSign_ne]
  exact mul_comm ..

theorem residueScale_ratio_tendsto {n L k q i h : ℕ} (hi : i<h) (hh : h<n)
    (budget : (∑ j ∈ range n, multiplicity n L k j) ≤ q) :
    Tendsto (fun τ => residueScale n L k q i τ/residueScale n L k q h τ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  induction h with
  | zero => omega
  | succ h ih =>
    have ht : Tendsto (fun τ : ℝ => τ^(scaleGap n L k q h)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow (scaleGap_pos (Nat.lt_of_succ_lt hh) budget).ne'] using
        (tendsto_id (x := 𝓝[>] (0:ℝ))).mono_right nhdsWithin_le_nhds |>.pow (scaleGap n L k q h)
    have step : Tendsto (fun τ => residueScale n L k q h τ/residueScale n L k q (h+1) τ)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
      apply (show Tendsto _ _ _ from (ht.div_const ((-nodeSign n (h+2))^(multiplicity n L k (h+1))))).congr' ?_ |>.mono_right ?_
      · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0<τ)
        exact (residueScale_adjacent hh budget hτ.ne').symm
      · simp
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with less|rfl
    · have lim := (ih less (by omega)).mul step
      apply (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa only [zero_mul] using lim).congr'
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0<τ)
      exact div_mul_div_cancel₀ (residueScale_ne hτ.ne')
    · exact step

end Waterdrop.Pencil
