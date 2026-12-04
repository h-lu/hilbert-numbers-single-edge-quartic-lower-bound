module

public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

/-! Strict positivity of the real monomial Gram matrix on an interval. -/

@[expose] public noncomputable section
namespace Waterdrop.MonomialGram
open Matrix MeasureTheory Polynomial Set

def matrix (b : ℕ) (l r : ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  fun i j => ∫ x in l..r, x^(i:ℕ)*x^(j:ℕ)

private theorem eval_ofFn {b : ℕ} (v : Fin b → ℝ) (x : ℝ) :
    (ofFn b v).eval x = ∑ i, v i * x^(i:ℕ) := by
  simp only [ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial]

theorem quadraticForm {b : ℕ} (l r : ℝ) (v : Fin b → ℝ) :
    v ⬝ᵥ (matrix b l r *ᵥ v) = ∫ x in l..r, ((ofFn b v).eval x)^2 := by
  let f := fun (i j : Fin b) (x : ℝ) => (v i*v j) * (x^(i:ℕ)*x^(j:ℕ))
  have hi (i j : Fin b) : Continuous (f i j) := by dsimp [f]; fun_prop
  have h (x : ℝ) : ((ofFn b v).eval x)^2 = ∑ i, ∑ j, f i j x := by
    rw [eval_ofFn,pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by dsimp [f]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_finsetSum _ fun j _ => hi i j).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_finsetSum fun j _ => (hi _ j).intervalIntegrable _ _]
  simp only [f,intervalIntegral.integral_const_mul,mulVec,dotProduct,matrix,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem posDef (b : ℕ) {l r : ℝ} (lr : l < r) : (matrix b l r).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    change star (∫ x in l..r, x^(j:ℕ)*x^(i:ℕ)) = ∫ x in l..r, x^(i:ℕ)*x^(j:ℕ)
    simp only [star_trivial,mul_comm]
  · intro v hv
    rw [star_trivial,quadraticForm]
    have existsPoint : ∃ x ∈ Icc l r, (ofFn b v).eval x ≠ 0 := by
      by_contra! h
      have zero := eq_zero_of_infinite_isRoot (ofFn b v)
        ((Icc_infinite lr).mono (fun x hx => h x hx))
      exact hv (injective_ofFn b (zero.trans (map_zero _).symm))
    obtain ⟨x,hx,nz⟩ := existsPoint
    exact intervalIntegral.integral_pos lr (((ofFn b v).continuous.pow 2).continuousOn)
      (fun _ _ => sq_nonneg _) ⟨x,hx,sq_pos_of_ne_zero nz⟩

end Waterdrop.MonomialGram
