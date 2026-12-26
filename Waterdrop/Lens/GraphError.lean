module

public import Waterdrop.Lens.SpeedInterpolation

/-! Uniform weighted interpolation of a complete rational coefficient.
The constant works for every real graph coordinate and every rational scale
in (0,1]. Diagonal and mixed estimates use the same construction. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.SpeedBarrier
open Polynomial Finset ChordExtension BottomTrace
open scoped Polynomial

def weightAt {m r₀ r₂ : ℕ} (a : GraphBasis m r₀) (b : GraphBasis m r₂) (z : ℝ) : ℝ :=
  Real.sqrt ((SparseBarrier.poly ℝ a.e).eval z*(SparseBarrier.poly ℝ b.e).eval z)

theorem weight_near {m r₀ r₂ l : ℕ} (a : GraphBasis m r₀) (b : GraphBasis m r₂)
    (mid : capacity m r₀+capacity m r₂=2*l) :
    ∃ C > (0:ℝ), ∀ z ∈ Set.Icc (0:ℝ) 2, weightAt a b z≤C*|z-1|^l := by
  let c := fun z : ℝ => Real.sqrt (a.cofactor.eval z*b.cofactor.eval z)
  have cont : Continuous c := (a.cofactor.continuous.mul b.cofactor.continuous).sqrt
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).bddAbove_image cont.continuousOn
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro z hz
  have eqn : (SparseBarrier.poly ℝ a.e).eval z*(SparseBarrier.poly ℝ b.e).eval z=
      ((z-1)^l)^2*(a.cofactor.eval z*b.cofactor.eval z) := by
    simp only [a.factor,b.factor,eval_mul,eval_pow,eval_sub,eval_one,eval_X]
    rw [← pow_mul,Nat.mul_comm l 2,← mid,pow_add]
    ring
  rw [weightAt,eqn,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hK (Set.mem_image_of_mem c hz)).trans (le_max_right ..)) (pow_nonneg (abs_nonneg _) _)

/-- All constants are chosen before α. The degree of the rational planar
representative is r−1 at most. The norm bound is global in the graph variable. -/
theorem interpolate_block {m r r₀ r₂ J : ℕ} (b : GraphBasis m r)
    (a : GraphBasis m r₀) (d : GraphBasis m r₂)
    (order : capacity m r₀ + capacity m r₂=2*capacity m r)
    (growth : m*(r₀-1)+m*(r₂-1)=2*(m*(r-1))) (P : ℚ[X]) (deg : P.natDegree≤J)
    (room : J<capacity m r) :
    ∃ C > (0:ℝ), ∀ α : ℚ, 0<α → α≤1 → ∃ U : Plane, U.totalDegree≤r-1 ∧
      ∀ z : ℝ, (α:ℝ)^J * |point z (z^m) U-(P.map (Rat.castHom ℝ)).eval ((z-1)/α)|
        ≤ C*weightAt a d z := by
  let L := capacity m r
  obtain ⟨T,E,units⟩ := b.unit_interpolants
  let k := fun i : Fin (J+1) => (⟨i.val,lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) room⟩ : Fin L)
  let Er := fun i : Fin (J+1) => (E (k i)).map (Rat.castHom ℝ)
  have unitBound (i : Fin (J+1)) : ∃ C > (0:ℝ), ∀ z : ℝ, |(Er i).eval z|≤C*weightAt a d z := by
    obtain ⟨_,dvd,low,_⟩ := units (k i)
    have vanish : (X-1)^L ∣ Er i := by
      obtain ⟨Q,hQ⟩ := dvd
      exact ⟨Q.map (Rat.castHom ℝ),by simp [Er,hQ,L]⟩
    have small := (natDegree_map_le (f := Rat.castHom ℝ) (p := E (k i))).trans_lt low
    change (Er i).natDegree < m*(r-1) at small
    exact BarrierDomination.geometric_mean a.factor d.factor a.positive d.positive order vanish
      (by rw [a.last_degree,d.last_degree,growth]; omega)
  choose B hB bound using unitBound
  let c := ∑ i : Fin (J+1), |(P.coeff i:ℝ)| * B i
  have cp : 0≤c := sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hB i).le
  refine ⟨c+1,by linarith,?_⟩
  intro α hα ha
  have ap : 0<(α:ℝ) := by exact_mod_cast hα
  have cap : (α:ℝ)≤1 := by exact_mod_cast ha
  let w := fun i : Fin (J+1) => P.coeff i/α^(i:ℕ)
  refine ⟨∑ i, scale (w i) (T (k i)),MvPolynomial.totalDegree_finsetSum_le
    (fun i _ => (degree_scale ..).trans (units (k i)).1),?_⟩
  intro z
  let x := (z-1)/(α:ℝ)
  have val : (P.map (Rat.castHom ℝ)).eval x = ∑ i : Fin (J+1), (P.coeff i:ℝ)*x^(i:ℕ) := by
    rw [(P.map _).eval_eq_sum_range' ((natDegree_map_le ..).trans_lt (Nat.lt_succ_of_le deg)),
      Fin.sum_univ_eq_sum_range (fun i => (P.coeff i:ℝ)*x^i)]
    simp
  have raw (i : Fin (J+1)) : (w i:ℝ)*(z-1)^(i:ℕ)=(P.coeff i:ℝ)*x^(i:ℕ) := by
    simp only [w,Rat.cast_div,Rat.cast_pow,x,div_pow]; ring
  have err : point z (z^m) (∑ i, scale (w i) (T (k i)))-(P.map (Rat.castHom ℝ)).eval x =
      ∑ i, (w i:ℝ)*(Er i).eval z := by
    rw [map_sum,val,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [point_scale,(units (k i)).2.2.2 z,mul_add,← raw]
    change (w i:ℝ)*(z-1)^(i:ℕ)+_ - _=_
    ring
  change (α:ℝ)^J * |point z (z^m) _-(P.map _).eval x|≤_
  rw [err]
  calc
    _ ≤ (α:ℝ)^J * ∑ i, |(w i:ℝ)*(Er i).eval z| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (pow_nonneg ap.le _)
    _ ≤ ∑ i : Fin (J+1), (|(P.coeff i:ℝ)| * B i)*weightAt a d z := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      have hi := Nat.le_of_lt_succ i.isLt
      have sc : (α:ℝ)^J*|(w i:ℝ)| ≤ |(P.coeff i:ℝ)| := by
        simp only [w,Rat.cast_div,Rat.cast_pow,abs_div,abs_pow,abs_of_pos ap]
        rw [mul_div_assoc',div_le_iff₀ (pow_pos ap _),mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ap.le cap hi) (abs_nonneg _)
      rw [abs_mul,← mul_assoc,mul_assoc (|(P.coeff i:ℝ)|)]
      exact mul_le_mul sc (bound i z) (abs_nonneg _) (abs_nonneg _)
    _ = c*weightAt a d z := by rw [← sum_mul]
    _ ≤ (c+1)*weightAt a d z := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end Waterdrop.Lens.SpeedBarrier
