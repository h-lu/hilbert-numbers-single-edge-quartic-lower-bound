module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic

/-! Rational approximation in a span of distinct powers on a short affine
interval. The proof matches Taylor coefficients by the falling-factorial
Vandermonde matrix, with an exact polynomial remainder for every basis jet. -/

@[expose] public noncomputable section
namespace Waterdrop.ShortArcJets
open Matrix Polynomial Set
open scoped Polynomial

def binomialMatrix {n : ℕ} (e : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun k i => ((e i).choose k:ℚ)

theorem binomialMatrix_det_ne_zero {n : ℕ} (e : Fin n → ℕ) (distinct : Function.Injective e) :
    (binomialMatrix e).det ≠ 0 := by
  let v := fun i => (e i:ℚ)
  have inj : Function.Injective v := fun i j eq => distinct (by change (e i:ℚ)=(e j:ℚ) at eq; exact_mod_cast eq)
  have vand := Matrix.det_vandermonde_ne_zero_iff.mpr inj
  have iden := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v (fun k => descPochhammer ℚ k)
    (fun k => descPochhammer_natDegree ℚ k) (fun k => monic_descPochhammer ℚ k)
  have eqn : (of (fun i k : Fin n => (descPochhammer ℚ k).eval (v i))) =
      of (fun i k : Fin n => (k.val.factorial:ℚ)*(binomialMatrix e)ᵀ i k) := by
    ext i k
    simp [v,binomialMatrix,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose]
  rw [iden,eqn,det_mul_row,det_transpose] at vand
  exact right_ne_zero_of_mul vand

/-- Match every unit jet exactly through order n−1. The quotient of the
unmatched tail by Xⁿ is a rational polynomial. -/
theorem basis_remainder {n : ℕ} (e : Fin n → ℕ) (distinct : Function.Injective e) :
    ∃ (w : Fin n → Fin n → ℚ) (R : Fin n → ℚ[X]), ∀ k : Fin n,
      (∑ i, C (w k i)*(1+X)^(e i)) = X^(k:ℕ) + X^n*R k := by
  let M := binomialMatrix e
  let w := fun k : Fin n => M⁻¹ *ᵥ (fun j => if k=j then (1:ℚ) else 0)
  have solve (k : Fin n) : M *ᵥ w k = fun j => if k=j then (1:ℚ) else 0 := by
    rw [show w k = _ from rfl,mulVec_mulVec,mul_nonsing_inv M (isUnit_iff_ne_zero.mpr (binomialMatrix_det_ne_zero e distinct)),one_mulVec]
  have dvd (k : Fin n) : X^n ∣ (∑ i, C (w k i)*(1+X)^(e i)) - (X:ℚ[X])^(k:ℕ) := by
    apply X_pow_dvd_iff.mpr
    intro a ha
    let j : Fin n := ⟨a,ha⟩
    have h := congrFun (solve k) j
    rw [coeff_sub,finsetSum_coeff,coeff_X_pow,sub_eq_zero]
    simp only [coeff_C_mul,coeff_one_add_X_pow]
    change (∑ i, w k i*((e i).choose (j:ℕ):ℚ)) = _
    simpa [Matrix.mulVec,dotProduct,M,binomialMatrix,mul_comm,Fin.ext_iff,j,eq_comm] using h
  choose R hR using dvd
  exact ⟨w,R,fun k => by rw [← hR]; ring⟩

/-- Rational weights at every rational 0<α≤1. The exponent n−deg P is the
order of the spatial approximation in the short coordinate z=1+αx. -/
theorem approximation_rate {n : ℕ} (e : Fin n → ℕ) (distinct : Function.Injective e)
    (P : ℚ[X]) (deg : P.natDegree < n) :
    ∃ C > (0:ℝ), ∀ α : ℚ, 0 < α → α ≤ 1 → ∃ w : Fin n → ℚ, ∀ x ∈ Icc (-1:ℝ) 1,
      |(∑ i, (w i:ℝ)*(1+(α:ℝ)*x)^(e i))-(P.map (Rat.castHom ℝ)).eval x| ≤
        C*(α:ℝ)^(n-P.natDegree) := by
  obtain ⟨weights,R,iden⟩ := basis_remainder e distinct
  let ρ := Rat.castHom ℝ
  let Rr := fun k => (R k).map ρ
  choose U bound using fun k => (isCompact_Icc (a := (-1:ℝ)) (b := 1)).bddAbove_image
    ((Rr k).continuous.abs.continuousOn)
  let C := 1+∑ k : Fin n, |(P.coeff k:ℝ)| * |U k|
  have Cp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨C,Cp,?_⟩
  intro α hα small
  let w := fun i => ∑ k : Fin n, P.coeff k/α^(k:ℕ)*weights k i
  have ap : (0:ℝ)<α := by exact_mod_cast hα
  have cap : (α:ℝ)≤1 := by exact_mod_cast small
  refine ⟨w,?_⟩
  intro x hx
  have hx' : |x| ≤ 1 := abs_le.mpr hx
  have ax : (α:ℝ)*x ∈ Icc (-1:ℝ) 1 := abs_le.mp (by
    rw [abs_mul,abs_of_pos ap]
    exact (mul_le_of_le_one_right ap.le hx').trans cap)
  have evalBasis (k : Fin n) : (∑ i, (weights k i:ℝ)*(1+α*x)^(e i)) =
      ((α:ℝ)*x)^(k:ℕ)+((α:ℝ)*x)^n*(Rr k).eval (α*x) := by
    have h := congrArg (fun p : ℚ[X] => (p.map ρ).eval ((α:ℝ)*x)) (iden k)
    simpa [Rr,ρ,Polynomial.map_sum,Polynomial.eval_finsetSum] using h
  have evalP : (P.map ρ).eval x = ∑ k : Fin n, (P.coeff k:ℝ)*x^(k:ℕ) := by
    have degree : (P.map ρ).natDegree < n := (natDegree_map_le ..).trans_lt deg
    rw [(P.map ρ).eval_eq_sum_range' degree,Fin.sum_univ_eq_sum_range (fun k => (P.coeff k:ℝ)*x^k)]
    simp [ρ,coeff_map]
  let rem := fun k : Fin n => (P.coeff k:ℝ)*(α:ℝ)^(n-k)*x^n*(Rr k).eval (α*x)
  have error : (∑ i, (w i:ℝ)*(1+α*x)^(e i)) - (P.map ρ).eval x = ∑ k, rem k := by
    have expanded : (∑ i, (w i:ℝ)*(1+α*x)^(e i)) =
        ∑ k : Fin n, ((P.coeff k:ℝ)/(α:ℝ)^(k:ℕ))*(∑ i, (weights k i:ℝ)*(1+α*x)^(e i)) := by
      simp only [w,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    rw [expanded,evalP,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [evalBasis,mul_pow,mul_pow]
    have power : (α:ℝ)^(k:ℕ)*α^(n-k) = α^n := by rw [← pow_add,Nat.add_sub_of_le k.isLt.le]
    dsimp [rem]
    field_simp [ap.ne']
    linear_combination -(P.coeff k:ℝ)*x^n*(Rr k).eval (α*x)*power
  rw [show Rat.castHom ℝ = ρ from rfl,error]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ k : Fin n, (|(P.coeff k:ℝ)| * |U k|)*(α:ℝ)^(n-P.natDegree) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : P.natDegree < k
      · simp [rem,coeff_eq_zero_of_natDegree_lt hk]
      have hr := (bound k (mem_image_of_mem (fun y => |(Rr k).eval y|) ax)).trans (le_abs_self _)
      have powle := pow_le_pow_of_le_one ap.le cap (Nat.sub_le_sub_left (le_of_not_gt hk) n)
      simp only [rem,abs_mul,abs_pow,abs_of_pos ap]
      calc
        _ ≤ |(P.coeff k:ℝ)| * (α:ℝ)^(n-P.natDegree)*1*|U k| := by
          gcongr
          exact pow_le_one₀ (abs_nonneg x) hx'
        _ = _ := by ring
    _ ≤ C*(α:ℝ)^(n-P.natDegree) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_nonneg ap.le _)

end Waterdrop.ShortArcJets
