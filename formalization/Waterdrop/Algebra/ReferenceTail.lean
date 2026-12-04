module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic

/-! The exact stable-denominator subtraction (C.1) for a linear pencil. -/

@[expose] public section

namespace Waterdrop.ReferenceTail

open scoped BigOperators

variable {K : Type*} [Field K]

/-- Finite geometric truncation and its exact tail at any nonsingular input. -/
theorem inverse_tail (A F t : K) (b : ℕ) (hF : F ≠ 0) (hP : F-t*A ≠ 0) :
    (F-t*A)⁻¹ - ∑ j ∈ Finset.range b, t^j*A^j/F^(j+1) =
      t^b*A^b/(F^b*(F-t*A)) := by
  have hterm (j : ℕ) : t^j*A^j/F^(j+1) = (t*A/F)^j/F := by
    rw [div_pow, mul_pow, pow_succ]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_div]
  have hg := geom_sum_mul_neg (t*A/F) b
  rw [div_pow, mul_pow] at hg
  have hf' := pow_ne_zero b hF
  field_simp [hF, hP, hf'] at hg ⊢
  linear_combination -hg

/-- Subtract the stable logarithmic derivative and the reference series
from (3.1). The interpolating polynomial cancels exactly. The coefficient
`g` can be specialized to `i c t^(L-1)`. -/
theorem reference_difference (R B F A dF dA t g series : K) (b : ℕ)
    (hF : F ≠ 0) (hP : F-t*A ≠ 0) :
    (R/(B*(F-t*A))-series/B + g*((dF-t*dA)/(F-t*A))) -
      ((R/B)*(∑ j ∈ Finset.range b, t^j*A^j/F^(j+1))-series/B + g*(dF/F)) =
      t^b*R*A^b/(B*F^b*(F-t*A)) + g*(t*(A*dF-dA*F)/(F*(F-t*A))) := by
  have hg := inverse_tail A F t b hF hP
  have hlog : (dF-t*dA)/(F-t*A)-dF/F = t*(A*dF-dA*F)/(F*(F-t*A)) := by
    field_simp [hF, hP]
    ring
  calc
    _ = (R/B)*((F-t*A)⁻¹-∑ j ∈ Finset.range b, t^j*A^j/F^(j+1)) +
      g*((dF-t*dA)/(F-t*A)-dF/F) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = _ := by rw [hg, hlog]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

end Waterdrop.ReferenceTail
