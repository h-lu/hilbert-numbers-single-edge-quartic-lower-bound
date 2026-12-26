module

public import Waterdrop.Algebra.PhasedPascal
public import Waterdrop.Analysis.ChordKernel
public import Mathlib.Analysis.Calculus.Taylor

/-! The Taylor matrix of the straight-edge kernel, including its sign and a
uniform remainder for each row. -/

@[expose] public noncomputable section
namespace Waterdrop.ChordKernel
open Complex Set Matrix
open scoped ComplexConjugate

theorem coefficient_contDiff (j d : ℕ) : ContDiff ℝ d (coefficient j) := by
  have base : ContDiff ℝ d (fun x : ℝ => (x:ℂ)-I) := ofRealCLM.contDiff.sub contDiff_const
  exact imCLM.contDiff.comp ((base.inv (fun x h => by simpa using congrArg Complex.im h)).pow _)

theorem iteratedDeriv_coefficient (j k : ℕ) :
    iteratedDeriv k (coefficient j) =
      fun v => (-1:ℝ)^k * ((j+1).ascFactorial k:ℝ) * coefficient (j+k) v := by
  induction k with
  | zero => simp
  | succ k ih =>
    funext v
    rw [iteratedDeriv_succ,ih,((coefficient_hasDerivAt (j+k) v).const_mul _).deriv,
      Nat.ascFactorial_succ,pow_succ]
    push_cast
    rw [Nat.add_succ]
    ring_nf

/-- Row j, column k of the Taylor coefficient matrix at the spatial origin. -/
def jetEntry (j k : ℕ) : ℝ := ((j+k).choose k:ℝ) * (I^j*conj (I^k)).re

theorem jetEntry_eq_derivative (j k : ℕ) :
    jetEntry j k = iteratedDeriv k (coefficient j) 0 / k.factorial := by
  have pole : coefficient (j+k) 0 = (I^j*I^k).re := by
    simp [coefficient,inv_I,pow_succ I (j+k),pow_add]
  have phase : conj (I^k) = (((-1:ℝ)^k:ℝ):ℂ) * I^k := by
    rw [map_pow,conj_I,ofReal_pow,← mul_pow]
    simp
  have h : (I^j*conj (I^k)).re = (-1:ℝ)^k * (I^j*I^k).re := by
    rw [phase,mul_left_comm,re_ofReal_mul]
  simp only [jetEntry,h,iteratedDeriv_coefficient,Nat.ascFactorial_eq_factorial_mul_choose,pole]
  push_cast
  field_simp

theorem jetMatrix_posDef (b : ℕ) : Matrix.PosDef (fun i j : Fin b => jetEntry i j) :=
  PhasedGram.binomial_posDef b (fun i => I^(i:ℕ)) (fun _ => pow_ne_zero _ I_ne_zero)

/-- Taylor through order b−1 with an explicit global bound on the remainder. -/
theorem coefficient_remainder {b : ℕ} (hb : 0 < b) (j : ℕ) (y : ℝ) :
    |coefficient j y - ∑ k : Fin b, jetEntry j k * y^(k:ℕ)| ≤
      ((j+b).choose b : ℝ) * |y|^b := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  by_cases hy : 0 = y
  · subst y
    rw [Fin.sum_univ_eq_sum_range (fun k => jetEntry j k * (0:ℝ)^k)]
    simp [Finset.sum_range_succ',jetEntry_eq_derivative]
  obtain ⟨z,_,remainder⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hy
    ((coefficient_contDiff j (n+1)).contDiffOn)
  have poly : taylorWithinEval (coefficient j) n (uIcc 0 y) 0 y =
      ∑ k : Fin (n+1), jetEntry j k * y^(k:ℕ) := by
    rw [taylor_within_apply,Fin.sum_univ_eq_sum_range (fun k => jetEntry j k * y^k)]
    apply Finset.sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hy)
      (coefficient_contDiff j k).contDiffAt left_mem_uIcc,jetEntry_eq_derivative]
    simp only [sub_zero,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [poly,sub_zero] at remainder
  rw [remainder,iteratedDeriv_coefficient,Nat.ascFactorial_eq_factorial_mul_choose]
  have fact : (0:ℝ) < ((n+1).factorial:ℝ) := by positivity
  simp only [Nat.cast_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    Nat.abs_cast]
  rw [div_le_iff₀ fact]
  calc
    _ ≤ (((n+1).factorial:ℝ)*((j+(n+1)).choose (n+1):ℝ))*1*|y|^(n+1) := by
      gcongr
      exact coefficient_bound _ _
    _ = _ := by rw [mul_one]; ac_rfl

end Waterdrop.ChordKernel
