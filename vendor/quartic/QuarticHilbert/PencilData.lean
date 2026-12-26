module

public import QuarticHilbert.TraceLift
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic

/-! The rational Gaussian pencil and its two prescribed edge differentials. -/
@[expose] public noncomputable section
namespace QuarticHilbert.Pencil

abbrev Gaussian := QuadraticAlgebra ℚ (-1) 0
abbrev UP := Polynomial Gaussian

def imaginaryUnit : Gaussian := QuadraticAlgebra.omega

def scale (n : ℕ) (τ : ℚ) (k : Fin n) : Gaussian :=
  algebraMap ℚ Gaussian (τ ^ (n - k.val))

/-- Each factor is w² − αr w + βr². Index zero has scale τⁿ. -/
def factors (n : ℕ) (τ α β : ℚ) : UP :=
  ∏ k : Fin n, (Polynomial.X^2 - Polynomial.C (algebraMap ℚ Gaussian α * scale n τ k) * Polynomial.X
    + Polynomial.C (algebraMap ℚ Gaussian β * (scale n τ k)^2))

def pencil (n : ℕ) (τ : ℚ) (t : Gaussian) : UP :=
  factors n τ 10 4 - Polynomial.C t * factors n τ 1 1

def lowerArg : UP := Polynomial.C imaginaryUnit * Polynomial.X
def upperArg : UP := Polynomial.X^2 - 1 + lowerArg

/-- Weighted logarithmic-derivative numerator along a parametrized polynomial edge. -/
def weighted (n : ℕ) (p w : UP) : UP := w^(12*n) * p.derivative.comp w * w.derivative

theorem natDegree_factors (n : ℕ) (τ α β : ℚ) : (factors n τ α β).natDegree ≤ 2*n := by
  unfold factors
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact (Polynomial.natDegree_add_le ..).trans (max_le
        ((Polynomial.natDegree_sub_le ..).trans (max_le (Polynomial.natDegree_X_pow_le _)
          ((Polynomial.natDegree_C_mul_le ..).trans (by simp)))) (by rw [Polynomial.natDegree_C]; decide))
    _ = _ := by simp [Nat.mul_comm]

theorem natDegree_pencil (n : ℕ) (τ : ℚ) (t : Gaussian) : (pencil n τ t).natDegree ≤ 2*n :=
  (Polynomial.natDegree_sub_le ..).trans (max_le (natDegree_factors ..)
    ((Polynomial.natDegree_C_mul_le ..).trans (natDegree_factors ..)))

theorem natDegree_lowerArg : lowerArg.natDegree ≤ 1 :=
  (Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le

theorem natDegree_upperArg : upperArg.natDegree ≤ 2 :=
  (Polynomial.natDegree_add_le ..).trans (max_le
    ((Polynomial.natDegree_sub_le ..).trans (max_le (Polynomial.natDegree_X_pow_le _) (by simp)))
    (natDegree_lowerArg.trans (by decide)))

theorem edge_degree_bounds {n : ℕ} (hn : 0 < n) (p : UP) (hp : p.natDegree ≤ 2*n) :
    (p.comp lowerArg).natDegree ≤ 2*n ∧ (p.comp upperArg).natDegree ≤ 4*n ∧
    (weighted n p lowerArg).natDegree ≤ 14*n-1 ∧
    (weighted n p upperArg).natDegree ≤ 28*n-1 := by
  have hcomp {w : UP} {b : ℕ} (hw : w.natDegree ≤ b) :
      (p.comp w).natDegree ≤ (2*n)*b := Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul hp hw)
  have hbound {w : UP} {b : ℕ} (hw : w.natDegree ≤ b) :
      (weighted n p w).natDegree ≤ (12*n)*b + (2*n-1)*b + (b-1) := by
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hw))
        (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul
          ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hp 1)) hw))))
      ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hw 1)))
  have l := hcomp natDegree_lowerArg
  have u := hcomp natDegree_upperArg
  have bl := hbound natDegree_lowerArg
  have bu := hbound natDegree_upperArg
  exact ⟨by omega, by omega, by omega, by omega⟩

structure AffineLift where
  constant : Plane Gaussian
  slope : Plane Gaussian

def AffineLift.atInput (data : AffineLift) (t : Plane Gaussian) : Plane Gaussian :=
  data.constant - t * data.slope

/-- Constant and subtracted slope coefficients at independent input. -/
def liftEdges (m n : ℕ) (τ : ℚ) (edge : UP → UP → UP) : AffineLift :=
  let lift (p : UP) := twoEdgeLift m (edge p lowerArg) (edge p upperArg)
  ⟨lift (factors n τ 10 4), lift (factors n τ 1 1)⟩

def polynomialLift (m n : ℕ) (τ : ℚ) := liftEdges m n τ Polynomial.comp
def numeratorLift (m n : ℕ) (τ : ℚ) := liftEdges m n τ (weighted n)

theorem lifted_degree_bounds {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hbudget : 28*n ≤ m*m)
    (τ : ℚ) :
    (polynomialLift m n τ).constant.totalDegree ≤ 3*m ∧
    (polynomialLift m n τ).slope.totalDegree ≤ 3*m ∧
    (numeratorLift m n τ).constant.totalDegree ≤ 3*m ∧
    (numeratorLift m n τ).slope.totalDegree ≤ 3*m := by
  have h (α β : ℚ) := edge_degree_bounds hn _ (natDegree_factors n τ α β)
  have h0 := h 10 4
  have h1 := h 1 1
  refine ⟨totalDegree_twoEdgeLift hm _ _ ?_ ?_, totalDegree_twoEdgeLift hm _ _ ?_ ?_,
    totalDegree_twoEdgeLift hm _ _ ?_ ?_, totalDegree_twoEdgeLift hm _ _ ?_ ?_⟩ <;> omega

theorem lifted_edge_identities (m n : ℕ) (τ : ℚ) (t : Gaussian) :
    let p := (polynomialLift m n τ).atInput (MvPolynomial.C t)
    let b := (numeratorLift m n τ).atInput (MvPolynomial.C t)
    edgeTrace m 0 p = (pencil n τ t).comp lowerArg ∧
    edgeTrace m 1 p = (pencil n τ t).comp upperArg ∧
    edgeTrace m 0 b = weighted n (pencil n τ t) lowerArg ∧
    edgeTrace m 1 b = weighted n (pencil n τ t) upperArg := by
  have hc (ℓ : Gaussian) : edgeTrace m ℓ (MvPolynomial.C t) = Polynomial.C t := by simp [edgeTrace]
  dsimp only [polynomialLift, numeratorLift, AffineLift.atInput, liftEdges]
  simp only [map_sub, map_mul, trace_twoEdgeLift_lower, trace_twoEdgeLift_upper, hc, pencil,
    weighted, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.derivative_C_mul, true_and]
  constructor <;> ring

/-- The coefficient embedding of the rational Gaussian algebra into ℂ. -/
noncomputable def complexEmbedding : Gaussian →+* ℂ where
  toFun z := ⟨z.re, z.im⟩
  map_zero' := by apply Complex.ext <;> simp
  map_one' := by
    apply Complex.ext
    · change ((1:ℚ):ℝ) = 1; norm_num
    · change ((0:ℚ):ℝ) = 0; norm_num
  map_add' a b := by apply Complex.ext <;> simp
  map_mul' a b := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring

@[simp] theorem complexEmbedding_re (z : Gaussian) : (complexEmbedding z).re = z.re := rfl
@[simp] theorem complexEmbedding_im (z : Gaussian) : (complexEmbedding z).im = z.im := rfl
@[simp] theorem complexEmbedding_I : complexEmbedding imaginaryUnit = Complex.I := by
  apply Complex.ext <;> simp [imaginaryUnit]
@[simp] theorem complexEmbedding_rat (r : ℚ) :
    complexEmbedding (algebraMap ℚ Gaussian r) = (r : ℂ) := by
  simp

theorem eval_edgeArgs (x : ℝ) :
    lowerArg.eval₂ complexEmbedding (x : ℂ) = Complex.I*x ∧
    upperArg.eval₂ complexEmbedding (x : ℂ) = x^2-1 + Complex.I*x := by
  simp [lowerArg, upperArg, Polynomial.eval₂_mul]

theorem complexEmbedding_injective : Function.Injective complexEmbedding := by
  intro z w h
  apply QuadraticAlgebra.ext
  · have e : (z.re : ℝ) = w.re := congrArg Complex.re h
    exact_mod_cast e
  · have e : (z.im : ℝ) = w.im := congrArg Complex.im h
    exact_mod_cast e

theorem eval_edgeTangents (x : ℝ) :
    lowerArg.derivative.eval₂ complexEmbedding (x : ℂ) = Complex.I ∧
    upperArg.derivative.eval₂ complexEmbedding (x : ℂ) = 2*x + Complex.I := by
  have htwo : complexEmbedding 2 = 2 := map_ofNat _ _
  norm_num [lowerArg, upperArg, Polynomial.eval₂_mul, htwo]

def complexFactor (n : ℕ) (τ α β : ℚ) (z : ℂ) : ℂ :=
  ∏ k : Fin n, (z^2 - (α:ℂ) * (τ:ℂ)^(n-k.val) * z + β * ((τ:ℂ)^(n-k.val))^2)

theorem eval_factors (n : ℕ) (τ α β : ℚ) (z : ℂ) :
    (factors n τ α β).eval₂ complexEmbedding z = complexFactor n τ α β z := by
  simp only [factors, complexFactor, Polynomial.eval₂_finsetProd, Polynomial.eval₂_add,
    Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_mul, map_pow, scale, complexEmbedding_rat]

theorem eval_pencil (n : ℕ) (τ : ℚ) (t : Gaussian) (z : ℂ) :
    (pencil n τ t).eval₂ complexEmbedding z =
      complexFactor n τ 10 4 z - complexEmbedding t * complexFactor n τ 1 1 z := by
  simp [pencil, Polynomial.eval₂_mul, eval_factors]

theorem eval_weighted (n : ℕ) (p w : UP) (x : ℂ) :
    (weighted n p w).eval₂ complexEmbedding x =
      (w.eval₂ complexEmbedding x)^(12*n) *
        ((p.map complexEmbedding).derivative.eval (w.eval₂ complexEmbedding x)) *
          w.derivative.eval₂ complexEmbedding x := by
  simp [weighted, Polynomial.eval₂_eq_eval_map, Polynomial.map_comp, Polynomial.eval_comp,
    Polynomial.derivative_map]

end QuarticHilbert.Pencil
