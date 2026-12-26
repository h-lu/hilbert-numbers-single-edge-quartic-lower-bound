module

public import Waterdrop.Algebra.ReducedBlocks

/-! Spatial pole removal after specializing the Hermite jet at one input. -/

@[expose] public noncomputable section
namespace Waterdrop.HermiteJet
open Polynomial
open scoped Polynomial

theorem specialized_divisibility {K : Type*} [Field K] (R : K[X]) {A B F G : K[X]}
    (L : ℕ) (t : K) (inv : B ∣ F*G-1) (power : B ∣ A^(L+1)) :
    B ∣ R-(F-C t*A)*(jet B A G R L).eval (C t) := by
  let d := (C F-X*C A)*jet B A G R L-C R
  have hx : B ∣ d.eval (C t) := by
    rw [eval_eq_sum_range]
    exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_left
      (clears_fixed_poles R L (ReducedBlocks.inverse_dvd_iff.mp inv) power i) _)
  rw [← neg_sub]
  exact dvd_neg.mpr (by simpa only [d,eval_sub,eval_mul,eval_C,eval_X] using hx)

end Waterdrop.HermiteJet
