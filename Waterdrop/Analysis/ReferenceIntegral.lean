module

public import Waterdrop.Algebra.StableReference
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The actual finite-axis integral of the regular reference is one real
polynomial in the input, even when the interval contains fixed Hermite nodes. -/

@[expose] public noncomputable section
namespace Waterdrop.StableReference
open Complex Polynomial Finset MeasureTheory
open scoped Polynomial

theorem coefficient_analyticAt (B A F G R : ℂ[X]) (L j : ℕ) {w : ℂ} (fw : F.eval w ≠ 0) :
    AnalyticAt ℂ (coefficient B A F G R L j) w :=
  ((numerator B A F G R L j).differentiable.analyticAt w).div ((F.differentiable.analyticAt w).pow _)
    (pow_ne_zero _ fw)

theorem form_analyticAt (B A F G R : ℂ[X]) (L b : ℕ) (g t : ℂ) {w : ℂ} (fw : F.eval w ≠ 0) :
    AnalyticAt ℂ (form B A F G R L b g t) w := by
  exact (analyticAt_fun_sum (range b) (fun j _ => analyticAt_const.mul (coefficient_analyticAt _ _ _ _ _ _ j fw))).add
    (analyticAt_const.mul ((analyticAt_const.mul (F.derivative.differentiable.analyticAt w)).div
      (F.differentiable.analyticAt w) fw))

/-- The endpoints and the logarithmic multiplier are arbitrary. Stability
on the axis is the sole integration hypothesis on the spatial polynomials. -/
theorem interval_polynomial (B A F G R : ℂ[X]) {L b : ℕ} (hb : L+1 ≤ b) (g : ℂ) (a d : ℝ)
    (stable : ∀ x : ℝ, F.eval (x:ℂ) ≠ 0) :
    ∃ Cₘ : ℝ[X], Cₘ.degree < (b : WithBot ℕ) ∧ ∀ t : ℝ,
      Cₘ.eval t = (∫ x in a..d, form B A F G R L b g (t:ℂ) (x:ℂ)).im := by
  let Q := fun j (x : ℝ) => coefficient B A F G R L j (x:ℂ)
  let logc := fun x : ℝ => g*F.derivative.eval (x:ℂ)/F.eval (x:ℂ)
  let k j := ∫ x in a..d, Q j x
  let c := ∫ x in a..d, logc x
  let poly := (∑ j ∈ range b, C (k j).im * X^j) + C c.im * X^(L-1)
  have regular (j : ℕ) : Continuous (Q j) := continuous_iff_continuousAt.mpr fun x =>
    (coefficient_analyticAt B A F G R L j (stable x)).continuousAt.comp continuous_ofReal.continuousAt
  have logreg : Continuous logc := (continuous_const.mul (F.derivative.continuous.comp continuous_ofReal)).div
    (F.continuous.comp continuous_ofReal) stable
  refine ⟨poly,?_,?_⟩
  · apply (degree_add_le _ _).trans_lt (max_lt _ _)
    · exact (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe b)).2 (fun j hj =>
        (degree_C_mul_X_pow_le j _).trans_lt (WithBot.coe_lt_coe.mpr (mem_range.mp hj))))
    · exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (show L-1 < b by omega))
  · intro t
    have term (j : ℕ) : IntervalIntegrable (fun x => (t:ℂ)^j*Q j x) volume a d :=
      (continuous_const.mul (regular j)).intervalIntegrable _ _
    have tail : IntervalIntegrable (fun x => (t:ℂ)^(L-1)*logc x) volume a d :=
      (continuous_const.mul logreg).intervalIntegrable _ _
    change poly.eval t =
      (∫ x in a..d, (∑ j ∈ range b, (t:ℂ)^j*Q j x) + (t:ℂ)^(L-1)*logc x).im
    have sumInt : IntervalIntegrable (fun x => ∑ j ∈ range b, (t:ℂ)^j*Q j x) volume a d := by
      exact (continuous_finsetSum _ (fun j _ => continuous_const.mul (regular j))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add sumInt tail,
      intervalIntegral.integral_finsetSum (fun j _ => term j)]
    simp only [intervalIntegral.integral_const_mul,add_im,im_sum,← ofReal_pow,im_ofReal_mul,
      poly,k,c,eval_add,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    simp only [mul_comm]

end Waterdrop.StableReference
