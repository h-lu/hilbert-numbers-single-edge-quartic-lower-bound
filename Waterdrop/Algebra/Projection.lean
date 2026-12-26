module

public import Waterdrop.Algebra.ReducedBlocks

/-! The coefficient of `t^(L+1)` in the real-axis projection. Both the
quadratic speed and the coefficients being reduced are explicit polynomials.
`highest_eq_top` identifies the result with the finite real-node fractions. -/

@[expose] public noncomputable section

namespace Waterdrop.Projection

open Polynomial Lagrange HermiteJet ResidueWeights ReducedBlocks
open scoped Polynomial BigOperators

def realPart (p : ℂ[X]) : ℝ[X] := ⟨p.coeff.mapRange Complex.re rfl⟩

@[simp] theorem eval_realPart (p : ℂ[X]) (x : ℝ) :
    (realPart p).eval x = (p.eval (x : ℂ)).re := by
  have hc (n : ℕ) : (realPart p).coeff n = (p.coeff n).re := rfl
  have hd : (realPart p).degree ≤ p.degree :=
    (degree_le_iff_coeff_zero ..).2 fun n h ↦ by rw [hc, coeff_eq_zero_of_degree_lt h]; rfl
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_natDegree hd)), eval_eq_sum_range]
  simp [hc, Complex.re_sum, ← Complex.ofReal_pow, Complex.mul_re]

def quadratic {K : Type*} [CommRing K] (v₀ v₁ v₂ : K) : K[X] :=
  C v₀ + monomial 1 v₁ + monomial 2 v₂

/-- `|F-tA|²`, as a polynomial in `t` with real spatial coefficients. -/
def speed (A : ℝ[X]) (F : ℂ[X]) : ℝ[X][X] :=
  quadratic ((realPart F)^2+(imag F)^2) (-2*A*realPart F) (A^2)

theorem eval_speed (A : ℝ[X]) (F : ℂ[X]) (x t : ℝ) :
    ((speed A F).eval (C t)).eval x =
      Complex.normSq (F.eval ↑x - ↑t*(↑(A.eval x) : ℂ)) := by
  simp [speed, quadratic, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]
  ring

/-- Spatial derivative of each of the three coefficients of the speed. -/
def speedDerivative (A : ℝ[X]) (F : ℂ[X]) : ℝ[X][X] :=
  quadratic ((realPart F)^2+(imag F)^2).derivative
    (-2*A*realPart F).derivative (A^2).derivative

def imaginaryJet (A B : ℝ[X]) (G : ℂ[X]) (R : ℝ[X]) (L : ℕ) : ℝ[X][X] :=
  ∑ j ∈ Finset.range (L+1), C (imag (block (lift B) (lift A) G (lift R) j)) * X^j

theorem imaginaryJet_coeff (A B : ℝ[X]) (G : ℂ[X]) (R : ℝ[X]) (L i : ℕ) :
    (imaginaryJet A B G R L).coeff i =
      if i ≤ L then imag (block (lift B) (lift A) G (lift R) i) else 0 := by
  classical
  simp [imaginaryJet]

/-- Coefficients (V_i) in (3.2). The real spatial numerator is divided by
the monic fixed divisor before adding the projected logarithmic derivative. -/
def projectedCoeff (A B R : ℝ[X]) (F G : ℂ[X]) (c : ℝ) (L i : ℕ) : ℝ[X] :=
  ((-C (R*imag F) - speed A F * imaginaryJet A B G R L).coeff i) /ₘ B +
    (C (C (c/2)) * (X^(L-1) * speedDerivative A F)).coeff i

private theorem quadratic_mul_high {K : Type*} [CommRing K]
    (v₀ v₁ v₂ : K) (p : K[X]) (j : ℕ) :
    (quadratic v₀ v₁ v₂ * p).coeff (j+2) =
      v₀*p.coeff (j+2) + v₁*p.coeff (j+1) + v₂*p.coeff j := by
  simp [quadratic, add_mul, coeff_monomial_mul]

/-- Coefficient extraction in the input variable, including the factor 1/2
and the derivative of the quadratic top coefficient. -/
theorem highest_eq_quotient (A B R : ℝ[X]) (F G : ℂ[X]) (c : ℝ) (j : ℕ)
    (hz : imag (block (lift B) (lift A) G (lift R) (j+1)) = 0) :
    projectedCoeff A B R F G c (j+1) (j+2) =
      -((A^2 * imag (block (lift B) (lift A) G (lift R) j)) /ₘ B) +
        C c * A * A.derivative := by
  have hlog : C (c/2) * (A^2).derivative = C c * A * A.derivative := by
    rw [derivative_sq]
    have hcc : (C (c/2) : ℝ[X]) * C 2 = C c := by
      rw [← map_mul]; congr 1; ring
    calc
      _ = (C (c/2) * C 2) * A * A.derivative := by ring
      _ = _ := by rw [hcc]
  have ht : (speedDerivative A F).coeff 2 = (A^2).derivative := by
    simp [speedDerivative, quadratic]
  simp [projectedCoeff, speed, quadratic_mul_high, imaginaryJet_coeff, hz,
    coeff_X_pow_mul', ht, hlog, neg_divByMonic]


section
variable {ι : Type*} [DecidableEq ι] {s marked : Finset ι} {a : ι → ℝ}

/-- Proposition 3.1 for the highest coefficient of (3.2), from a polynomial
inverse modulo the manuscript divisor. The field `F` can be any pencil
denominator satisfying the stated real-node conditions. -/
theorem highest_eq_top (hsub : marked ⊆ s) (ha : Set.InjOn a s)
    (R : ℝ[X]) (F G : ℂ[X]) (c : ℝ) (j : ℕ)
    (hi : lift ((nodal s a)^(j+1) * nodal marked a) ∣ F*G-1)
    (hn : ∀ i ∈ s, F.eval ↑(a i) ≠ 0)
    (hr : ∀ i ∈ marked, (F.eval ↑(a i)).im = 0) :
    let A := nodal s a
    let B := A^(j+1) * nodal marked a
    projectedCoeff A B R F G c (j+1) (j+2) =
      NodeMoments.top s a (fun i ↦ kappa s marked a F (j+1) i * R.eval (a i) - c) := by
  let A := nodal s a
  let D := nodal marked a
  let B := A^(j+1)*D
  have hB : B.Monic := (nodal_monic.pow _).mul nodal_monic
  have hz := highest_real hsub ha F G R (j+1) hi hr
  have hw := penultimate_weighted hsub ha F G R j hi hn hr
  dsimp only at hw ⊢
  rw [highest_eq_quotient _ _ _ _ _ _ _ hz, hw, mul_divByMonic_cancel_left _ hB,
    NodeMoments.common_log_correction, NodeMoments.top]

/-- The moment criterion on the actual projected coefficient, for any number
of vanishing moments (including the identically zero case). -/
theorem highest_degree_iff (hsub : marked ⊆ s) (ha : Set.InjOn a s)
    (R : ℝ[X]) (F G : ℂ[X]) (c : ℝ) (j b : ℕ)
    (hi : lift ((nodal s a)^(j+1) * nodal marked a) ∣ F*G-1)
    (hn : ∀ i ∈ s, F.eval ↑(a i) ≠ 0)
    (hr : ∀ i ∈ marked, (F.eval ↑(a i)).im = 0) :
    let A := nodal s a
    let B := A^(j+1) * nodal marked a
    (X^b * projectedCoeff A B R F G c (j+1) (j+2)).degree <
        ((2*s.card : ℕ) : WithBot ℕ) ↔
      ∀ m < b, NodeMoments.moment s a (fun i ↦ kappa s marked a F (j+1) i * R.eval (a i) - c) m = 0 := by
  dsimp only
  rw [highest_eq_top hsub ha R F G c j hi hn hr, NodeMoments.top_degree_iff]

end

end Waterdrop.Projection
