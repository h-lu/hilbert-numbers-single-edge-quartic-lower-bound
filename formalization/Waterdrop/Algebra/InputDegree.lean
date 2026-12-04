module

public import Waterdrop.Algebra.RealAxis

/-! Input-degree and logarithmic-residue consequences of the real-axis
projection. These hold independently of the scale choices. -/

@[expose] public noncomputable section
namespace Waterdrop.RealAxis
open Polynomial HermiteJet ResidueWeights Projection
open scoped Polynomial

private theorem quadratic_bound {K : Type*} [CommRing K] (a b c : K) :
    (quadratic a b c).natDegree ≤ 2 := by
  exact (natDegree_add_le ..).trans (max_le
    ((natDegree_add_le ..).trans (max_le (by simp) ((natDegree_monomial_le b).trans (by decide))))
    (natDegree_monomial_le c))

/-- The highest real Hermite remainder removes the apparent t^(L+2) term
of (3.2). Here L=j+1 includes all orders used in the paper. -/
theorem input_degree (A B R : ℝ[X]) (F G : ℂ[X]) (c : ℝ) (j : ℕ)
    (hreal : imag (block (lift B) (lift A) G (lift R) (j+1)) = 0) :
    (projected A B R F G c (j+1)).natDegree ≤ j+2 := by
  have jets : (imaginaryJet A B G R (j+1)).natDegree ≤ j := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [imaginaryJet_coeff]
    split_ifs with h
    · exact (by omega : i = j+1) ▸ hreal
    · rfl
  have raw_bound : (raw A B R F G (j+1)).natDegree ≤ j+2 := by
    refine (natDegree_sub_le ..).trans (max_le (by simp only [natDegree_neg,natDegree_C,Nat.zero_le]) ?_)
    have e := natDegree_mul_le (p := speed A F) (q := imaginaryJet A B G R (j+1))
    have sp : (speed A F).natDegree ≤ 2 := quadratic_bound ..
    omega
  have divided : (divideCoeffs B (raw A B R F G (j+1))).natDegree ≤ j+2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    change ((raw A B R F G (j+1)).coeff i) /ₘ B = 0
    rw [coeff_eq_zero_of_natDegree_lt (raw_bound.trans_lt hi),zero_divByMonic]
  refine (natDegree_add_le ..).trans (max_le divided ((natDegree_C_mul_le ..).trans ?_))
  have h := natDegree_mul_le (p := (X : ℝ[X][X])^((j+1)-1)) (q := speedDerivative A F)
  have d : (speedDerivative A F).natDegree ≤ 2 := quadratic_bound ..
  simp only [Nat.add_sub_cancel,natDegree_X_pow] at h ⊢
  omega

theorem log_residue_derivative (g : ℝ → ℝ) (d : ℝ → ℂ) (x : ℝ) :
    deriv (fun t => (Complex.I*(g t : ℂ)*d t/d t).re) x = 0 := by
  have e : (fun t => (Complex.I*(g t : ℂ)*d t/d t).re) = fun _ => 0 := by
    funext t
    by_cases hn : d t = 0
    · simp [hn]
    · exact real_log_residue _ _ hn
  rw [e,deriv_const]

end Waterdrop.RealAxis
