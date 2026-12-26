module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Tactic

/-! Whole-line domination of an interpolation error by two nonnegative
polynomial barriers. Vanishing orders at one and growth degrees at infinity
are independent hypotheses. The estimate includes the common zero. -/

@[expose] public noncomputable section
namespace Waterdrop.BarrierDomination
open Polynomial Asymptotics Bornology Filter Set Metric
open scoped Polynomial

theorem positive_denominator {P Q : ℝ[X]} (pos : ∀ z : ℝ, 0<Q.eval z) (deg : P.degree≤Q.degree) :
    ∃ C > (0:ℝ), ∀ z : ℝ, |P.eval z|≤C*Q.eval z := by
  obtain ⟨c,hc,tail⟩ := isBigO_iff'.mp (isBigO_cobounded_of_degree_le deg)
  obtain ⟨r,_,out⟩ := (hasBasis_cobounded_compl_closedBall (0:ℝ)).eventually_iff.mp tail
  let f := fun z : ℝ => |P.eval z|/Q.eval z
  have cont : Continuous f := P.continuous.abs.div Q.continuous (fun z => (pos z).ne')
  obtain ⟨K,bound⟩ := (isCompact_closedBall (0:ℝ) r).bddAbove_image cont.continuousOn
  refine ⟨max c K,hc.trans_le (le_max_left ..),?_⟩
  intro z
  by_cases inside : z∈closedBall 0 r
  · have b := bound (mem_image_of_mem f inside)
    exact ((div_le_iff₀ (pos z)).mp b).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pos z).le)
  · have h := out inside
    simp only [Real.norm_eq_abs,abs_of_pos (pos z)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pos z).le)

theorem cofactor_positive {B R : ℝ[X]} {L : ℕ} (ev : Even L) (eqn : B=(X-1)^L*R)
    (norm : R.eval 1=1) (pos : ∀ z : ℝ, z≠1 → 0<B.eval z) : ∀ z : ℝ, 0<R.eval z := by
  intro z
  by_cases one : z=1
  · simp [one,norm]
  have h := pos z one
  rw [eqn,eval_mul] at h
  exact pos_of_mul_pos_right h (by simpa using ev.pow_nonneg (z-1))

/-- The geometric mean estimate after division by the common zero.
For equal barriers it specializes to domination by a single barrier. -/
theorem geometric_mean {B₀ B₂ R₀ R₂ E : ℝ[X]} {l₀ l₁ l₂ : ℕ}
    (f₀ : B₀=(X-1)^l₀*R₀) (f₂ : B₂=(X-1)^l₂*R₂)
    (p₀ : ∀ z, 0<R₀.eval z) (p₂ : ∀ z, 0<R₂.eval z)
    (order : l₀+l₂=2*l₁) (vanish : (X-1)^l₁ ∣ E)
    (growth : 2*E.natDegree≤B₀.natDegree+B₂.natDegree) :
    ∃ C > (0:ℝ), ∀ z : ℝ, |E.eval z| ≤ C*Real.sqrt (B₀.eval z*B₂.eval z) := by
  by_cases zero : E=0
  · exact ⟨1,zero_lt_one,fun z => by simp [zero,Real.sqrt_nonneg]⟩
  obtain ⟨Q,eqn⟩ := vanish
  have qnz : Q≠0 := fun h => zero (by simp [eqn,h])
  have nz (R : ℝ[X]) (p : ∀ z, 0<R.eval z) : R≠0 := fun h => by simpa [h] using p 0
  have xn : (X-1:ℝ[X])≠0 := by simpa using X_sub_C_ne_zero (1:ℝ)
  have xd : (X-1:ℝ[X]).natDegree=1 := by simpa using natDegree_X_sub_C (1:ℝ)
  have prodNz := mul_ne_zero (nz _ p₀) (nz _ p₂)
  have deg : (Q^2).degree≤(R₀*R₂).degree := by
    rw [degree_eq_natDegree (pow_ne_zero _ qnz),degree_eq_natDegree prodNz]
    rw [Nat.cast_le]
    rw [natDegree_mul (nz _ p₀) (nz _ p₂),natDegree_pow]
    rw [eqn,f₀,f₂,natDegree_mul (pow_ne_zero _ xn) qnz,
      natDegree_mul (pow_ne_zero _ xn) (nz _ p₀),natDegree_mul (pow_ne_zero _ xn) (nz _ p₂)] at growth
    simp only [natDegree_pow,xd,mul_one] at growth
    omega
  obtain ⟨c,hc,h⟩ := positive_denominator (P := Q^2) (Q := R₀*R₂)
    (fun z => by rw [eval_mul]; exact mul_pos (p₀ z) (p₂ z)) deg
  refine ⟨Real.sqrt c,Real.sqrt_pos.mpr hc,?_⟩
  intro z
  have prod : B₀.eval z*B₂.eval z=((z-1)^l₁)^2*(R₀.eval z*R₂.eval z) := by
    simp only [f₀,f₂,eval_mul,eval_pow,eval_sub,eval_X,eval_one]
    rw [← pow_mul, Nat.mul_comm l₁ 2, ← order,pow_add]
    ring
  have bound := h z
  rw [eval_pow,abs_of_nonneg (sq_nonneg _),eval_mul] at bound
  rw [eqn,eval_mul,eval_pow,eval_sub,eval_X,eval_one,abs_mul,prod,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  have qb : |Q.eval z| ≤ Real.sqrt c*Real.sqrt (R₀.eval z*R₂.eval z) := by
    rw [← Real.sqrt_mul hc.le,← Real.sqrt_sq_eq_abs (Q.eval z)]
    exact Real.sqrt_le_sqrt bound
  linarith only [mul_le_mul_of_nonneg_left qb (abs_nonneg ((z-1)^l₁))]

end Waterdrop.BarrierDomination
