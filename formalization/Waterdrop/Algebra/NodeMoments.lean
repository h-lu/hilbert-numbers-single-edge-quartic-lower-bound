module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic

/-! Polynomial numerators of sums of simple fractions. All degree bounds use
`degree`, so that the zero polynomial has degree bottom. The recurrence in
`shiftNumerator` is polynomial long division at infinity. -/

@[expose] public section

namespace Waterdrop.NodeMoments

open Lagrange Polynomial
open scoped BigOperators Polynomial

variable {ι K : Type*} [DecidableEq ι] [Field K]

/-- The moments of the signed weights, starting at exponent zero. -/
def moment (s : Finset ι) (a w : ι → K) (k : ℕ) : K :=
  ∑ i ∈ s, w i * a i ^ k

/-- Common numerator of the simple fractions after multiplying each weight
by the `k`th power of its node. -/
noncomputable def numerator (s : Finset ι) (a w : ι → K) (k : ℕ) : K[X] :=
  ∑ i ∈ s, C (w i * a i ^ k) * nodal (s.erase i) a

/-- The polynomial `-A² ∑ wᵢ/(X-aᵢ)` of the highest input block. -/
noncomputable def top (s : Finset ι) (a w : ι → K) : K[X] :=
  -(nodal s a * numerator s a w 0)

theorem numerator_degree_lt (s : Finset ι) (a w : ι → K) (k : ℕ) :
    (numerator s a w k).degree < (s.card : WithBot ℕ) := by
  apply (degree_sum_le s _).trans_lt
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2
  intro i hi
  by_cases hzero : w i * a i ^ k = 0
  · simp [hzero]
  · rw [degree_C_mul hzero, degree_nodal]
    exact WithBot.coe_lt_coe.mpr (Finset.card_erase_lt_of_mem hi)

/-- Multiplication by the indeterminate shifts the entire moment list by one
and extracts its constant moment as the quotient of polynomial division. -/
theorem shiftNumerator (s : Finset ι) (a w : ι → K) (k : ℕ) :
    X * numerator s a w k =
      C (moment s a w k) * nodal s a + numerator s a w (k+1) := by
  simp only [numerator, moment, map_sum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [nodal_eq_mul_nodal_erase hi]
  simp only [pow_succ, ← mul_assoc (w i), map_mul]
  ring

theorem moment_of_shift (s : Finset ι) (a w : ι → K) (k : ℕ) :
    (X * numerator s a w k).coeff s.card = moment s a w k := by
  rw [shiftNumerator, coeff_add, coeff_eq_zero_of_degree_lt (numerator_degree_lt s a w _),
    add_zero, coeff_C_mul]
  have h := (nodal_monic (s := s) (v := a)).coeff_natDegree
  rw [natDegree_nodal] at h
  rw [h, mul_one]

theorem shift_eq_of_vanishing (s : Finset ι) (a w : ι → K) (b : ℕ)
    (hz : ∀ j < b, moment s a w j = 0) :
    X ^ b * numerator s a w 0 = numerator s a w b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_assoc, ih (fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)),
      shiftNumerator, hz b (Nat.lt_succ_self b), map_zero, zero_mul, zero_add]

private theorem unshift_degree_le (p : K[X]) : p.degree ≤ (X*p).degree := by
  by_cases h : p = 0
  · simp [h]
  · simpa [mul_comm] using (degree_lt_degree_mul_X h).le

/-- A subtraction-free form of the expansion-at-infinity criterion, valid
for every number of moments, including when the numerator vanishes. -/
theorem shifted_degree_lt_iff (s : Finset ι) (a w : ι → K) (b : ℕ) :
    (X ^ b * numerator s a w 0).degree < (s.card : WithBot ℕ) ↔
      ∀ j < b, moment s a w j = 0 := by
  constructor
  · induction b with
    | zero => simp
    | succ b ih =>
      intro h
      rw [pow_succ', mul_assoc] at h
      have hz := ih ((unshift_degree_le _).trans_lt h)
      have heq := shift_eq_of_vanishing s a w b hz
      rw [heq] at h
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact hz j hj
      · rw [← moment_of_shift]
        exact coeff_eq_zero_of_degree_lt h
  · intro hz
    rw [shift_eq_of_vanishing s a w b hz]
    exact numerator_degree_lt s a w b

/-- The exact top-block degree test. Using `b + degree` also covers bounds
below zero in the usual degree convention. -/
theorem top_degree_iff (s : Finset ι) (a w : ι → K) (b : ℕ) :
    (X ^ b * top s a w).degree < ((2*s.card : ℕ) : WithBot ℕ) ↔
      ∀ j < b, moment s a w j = 0 := by
  rw [← shifted_degree_lt_iff]
  have hpoly : X ^ b * top s a w = -(nodal s a * (X^b * numerator s a w 0)) := by
    unfold top
    ring
  rw [hpoly, degree_neg, degree_mul, degree_nodal, two_mul, Nat.cast_add]
  exact WithBot.add_lt_add_iff_left (WithBot.coe_ne_bot)

/-- The first surviving moment determines the degree, with no loss in either
direction. In particular it proves that the polynomial is nonzero. -/
theorem top_exact_degree (s : Finset ι) (a w : ι → K) {b : ℕ}
    (hz : ∀ j < b, moment s a w j = 0) (hn : moment s a w b ≠ 0) :
    top s a w ≠ 0 ∧ (top s a w).natDegree + b + 1 = 2*s.card := by
  have h₀ := (top_degree_iff s a w b).2 hz
  have h₁ : ¬ (X ^ (b+1) * top s a w).degree < ((2*s.card : ℕ) : WithBot ℕ) :=
    fun h ↦ hn ((top_degree_iff s a w _).1 h b (Nat.lt_succ_self b))
  have htop : top s a w ≠ 0 := by
    intro h
    apply h₁
    rw [h, mul_zero, degree_zero]
    exact WithBot.bot_lt_coe _
  have hh (j : ℕ) : (X ^ j * top s a w).degree =
      (((top s a w).natDegree + j : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) htop),
      natDegree_X_pow_mul j htop, Nat.add_comm]
  rw [hh] at h₀ h₁
  have lo : (top s a w).natDegree + b < 2*s.card := WithBot.coe_lt_coe.mp h₀
  have hi : ¬ (top s a w).natDegree + (b+1) < 2*s.card := fun h ↦ h₁ (WithBot.coe_lt_coe.mpr h)
  exact ⟨htop, by omega⟩

/-- The derivative term supplies the same residue at every indexed node. -/
theorem common_log_correction (s : Finset ι) (a w : ι → K) (c : K) :
    top s a (fun i ↦ w i - c) =
      top s a w + C c * nodal s a * (nodal s a).derivative := by
  have hd : (nodal s a).derivative = ∑ i ∈ s, nodal (s.erase i) a := by
    exact derivative_nodal
  have hnum : numerator s a (fun i ↦ w i - c) 0 =
      numerator s a w 0 - C c * (nodal s a).derivative := by
    simp [numerator, hd, map_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [top, hnum]
  ring

/-- Evaluation on the complement of the nodes recovers the rational
presentation on the right of (3.3). -/
theorem eval_top (s : Finset ι) (a w : ι → K) {x : K} (hx : ∀ i ∈ s, x ≠ a i) :
    (top s a w).eval x =
      -((nodal s a).eval x)^2 * ∑ i ∈ s, w i / (x - a i) := by
  have he (i : ι) (hi : i ∈ s) : (nodal (s.erase i) a).eval x =
      (nodal s a).eval x / (x - a i) := by
    apply (eq_div_iff (sub_ne_zero.mpr (hx i hi))).2
    simpa [mul_comm] using congrArg (Polynomial.eval x) (nodal_eq_mul_nodal_erase (v := a) hi).symm
  simp only [top, numerator, pow_zero, mul_one, eval_neg, eval_mul, eval_finsetSum, eval_C]
  rw [neg_mul]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [he i hi]
  ring

end Waterdrop.NodeMoments
