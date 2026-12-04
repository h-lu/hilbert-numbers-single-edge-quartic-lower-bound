module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic

/-! Hermite removal of the fixed poles of a linear pencil. Spatial
polynomials are coefficients of a second polynomial in the input parameter.
Consequently divisibility holds coefficient by coefficient. -/

@[expose] public section

namespace Waterdrop.HermiteJet

open Polynomial Lagrange
open scoped BigOperators Polynomial

section Geometric
variable {T : Type*} [CommRing T]

/-- A truncated geometric reciprocal in any commutative ring where the
spatial factor is nilpotent and the leading denominator has an inverse. -/
theorem finite_reciprocal (A F G R t : T) (L : ℕ)
    (hinv : F * G = 1) (hnil : A^(L+1) = 0) :
    (F - t*A) * (∑ j ∈ Finset.range (L+1), R*A^j*G^(j+1)*t^j) = R := by
  have term (j : ℕ) : R*A^j*G^(j+1)*t^j = R*G*(t*A*G)^j := by
    rw [mul_pow, mul_pow, pow_succ G]
    ring
  simp_rw [term]
  rw [← Finset.mul_sum]
  have factor : (F-t*A)*(R*G) = R*(1-t*A*G) := by
    linear_combination R*hinv
  rw [← mul_assoc, factor, mul_assoc, mul_neg_geom_sum, mul_pow, mul_pow, hnil]
  simp

end Geometric

section Nodal
variable {ι K : Type*} [Field K] [DecidableEq ι]

/-- Clearing the simple fractions of the pencil retains their node values
for any polynomial tail. -/
noncomputable def cleared (s : Finset ι) (a jump : ι → K) (z₀ : K) (tail : K[X]) : K[X] :=
  nodal s a * (C z₀ + tail) +
    ∑ i ∈ s, C (jump i) * X * nodal (s.erase i) a

theorem cleared_eval_node (s : Finset ι) (a jump : ι → K) (z₀ : K)
    (tail : K[X]) {i : ι} (hi : i ∈ s) :
    (cleared s a jump z₀ tail).eval (a i) =
      a i * (nodal s a).derivative.eval (a i) * jump i := by
  simp only [cleared, eval_add, eval_mul, eval_finsetSum, eval_C, eval_X,
    eval_nodal_at_node hi, zero_mul, zero_add, eval_nodal_derivative_eval_node_eq hi]
  rw [Finset.sum_eq_single_of_mem i hi]
  · ring
  · intro j _ hji
    rw [eval_nodal_at_node (Finset.mem_erase.mpr ⟨Ne.symm hji, hi⟩), mul_zero]

theorem cleared_ne_zero_at_nodes {s : Finset ι} {a jump : ι → K}
    (hdist : Set.InjOn a s) (ha : ∀ i ∈ s, a i ≠ 0) (hj : ∀ i ∈ s, jump i ≠ 0)
    (z₀ : K) (tail : K[X]) (i : ι) (hi : i ∈ s) :
    (cleared s a jump z₀ tail).eval (a i) ≠ 0 := by
  rw [cleared_eval_node _ _ _ _ _ hi, eval_nodal_derivative_eval_node_eq hi]
  refine mul_ne_zero (mul_ne_zero (ha i hi) (eval_nodal_not_at_node ?_)) (hj i hi)
  intro j hj heq
  have mem := Finset.mem_erase.mp hj
  exact mem.1 (hdist hi mem.2 heq).symm

omit [DecidableEq ι] in
theorem isCoprime_nodal {s : Finset ι} {a : ι → K} {F : K[X]}
    (h : ∀ i ∈ s, F.eval (a i) ≠ 0) : IsCoprime F (nodal s a) := by
  apply IsCoprime.prod_right
  intro i hi
  apply IsCoprime.symm
  exact ((irreducible_X_sub_C (a i)).coprime_iff_not_dvd).2
    (fun hd ↦ h i hi (dvd_iff_isRoot.1 hd))

omit [DecidableEq ι] in
theorem fixed_divisor {s marked : Finset ι} (hm : marked ⊆ s) {a : ι → K}
    {F : K[X]} (h : ∀ i ∈ s, F.eval (a i) ≠ 0) (L : ℕ) :
    IsCoprime F ((nodal s a)^L * nodal marked a) ∧
      (nodal s a)^L * nodal marked a ∣ (nodal s a)^(L+1) := by
  constructor
  · exact ((isCoprime_nodal h).pow_right).mul_right
      (isCoprime_nodal (fun i hi ↦ h i (hm hi)))
  · rw [pow_succ]
    exact mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset marked s _ hm)

end Nodal

section PolynomialJet
variable {K : Type*} [Field K]

/-- One polynomial representative of the inverse of `F` modulo `B`. -/
theorem exists_inverse {B F : K[X]} (hc : IsCoprime F B) :
    ∃ G : K[X], AdjoinRoot.mk B F * AdjoinRoot.mk B G = 1 := by
  obtain ⟨G, M, h⟩ := hc
  refine ⟨G, ?_⟩
  simpa [mul_comm] using congrArg (AdjoinRoot.mk B) h

/-- Degree-bounded Hermite coefficient, with an explicit inverse representative. -/
noncomputable def block (B A G R : K[X]) (j : ℕ) : K[X] :=
  (R*A^j*G^(j+1)) %ₘ B

theorem block_degree_lt (B A G R : K[X]) (j : ℕ) (hB : B.Monic) :
    (block B A G R j).degree < B.degree :=
  degree_modByMonic_lt _ hB

/-- The second variable is the independent input `t`. -/
noncomputable def jet (B A G R : K[X]) (L : ℕ) : K[X][X] :=
  ∑ j ∈ Finset.range (L+1), C (block B A G R j) * X^j

theorem quotient_block (B A G R : K[X]) (j : ℕ) :
    AdjoinRoot.mk B (block B A G R j) =
      AdjoinRoot.mk B R * (AdjoinRoot.mk B A)^j * (AdjoinRoot.mk B G)^(j+1) := by
  simp [block, modByMonic_eq_sub_mul_div]

/-- Every input coefficient of the pole-removal numerator is divisible by
the full fixed divisor, with its multiplicities, before evaluating `t`. -/
theorem clears_fixed_poles {B A F G : K[X]} (R : K[X]) (L : ℕ)
    (hinv : AdjoinRoot.mk B F * AdjoinRoot.mk B G = 1) (hpow : B ∣ A^(L+1))
    (i : ℕ) :
    B ∣ ((C F-X*C A)*jet B A G R L-C R).coeff i := by
  let m := AdjoinRoot.mk B
  have hm : (m A)^(L+1) = 0 := by
    simpa [m, ← map_pow] using (AdjoinRoot.mk_eq_zero.mpr hpow)
  have eqn := finite_reciprocal (C (m A)) (C (m F)) (C (m G)) (C (m R))
    (X : (AdjoinRoot B)[X]) L
    (by rw [← map_mul, hinv, map_one])
    (by rw [← map_pow, hm, map_zero])
  have h : (((C F-X*C A)*jet B A G R L-C R).map m) = 0 := by
    simp only [jet, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_sum, Polynomial.map_pow, quotient_block,
      map_mul, map_pow, m, sub_eq_zero]
    exact eqn
  apply AdjoinRoot.mk_eq_zero.mp
  simpa only [coeff_map, coeff_zero] using congrArg (fun p : (AdjoinRoot B)[X] ↦ p.coeff i) h

end PolynomialJet

end Waterdrop.HermiteJet
