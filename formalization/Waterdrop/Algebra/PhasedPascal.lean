module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic

/-! Positive definite real Gram matrices from a real basis with complex column
phases. The binomial kernel is an application of Vandermonde's identity. -/

@[expose] public noncomputable section
namespace Waterdrop.PhasedGram
open Matrix Complex
open scoped ComplexConjugate

/-- Splitting the complex columns into real and imaginary components preserves
real linear independence when every phase is nonzero. -/
theorem posDef {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.det ≠ 0) (z : n → ℂ) (hz : ∀ i, z i ≠ 0) :
    Matrix.PosDef (fun i j => (∑ k, A k i * A k j) * (z i * conj (z j)).re) := by
  let Q : Matrix (n ⊕ n) n ℝ := fun t i =>
    Sum.elim (fun k => A k i * (z i).re) (fun k => A k i * (z i).im) t
  have inj : Function.Injective Q.mulVec := by
    intro x y eqn
    have hre := Matrix.mulVec_injective_of_det_ne_zero hA (a₁ := fun i => (z i).re*x i)
      (a₂ := fun i => (z i).re*y i) (by
        funext k
        simpa only [mulVec,dotProduct,Q,Sum.elim_inl,mul_assoc] using congrFun eqn (Sum.inl k))
    have him := Matrix.mulVec_injective_of_det_ne_zero hA (a₁ := fun i => (z i).im*x i)
      (a₂ := fun i => (z i).im*y i) (by
        funext k
        simpa only [mulVec,dotProduct,Q,Sum.elim_inr,mul_assoc] using congrFun eqn (Sum.inr k))
    funext i
    by_cases hr : (z i).re = 0
    · have hi : (z i).im ≠ 0 := fun h => hz i (Complex.ext hr h)
      exact mul_left_cancel₀ hi (congrFun him i)
    · exact mul_left_cancel₀ hr (congrFun hre i)
  have gram : Qᴴ * Q = (fun i j => (∑ k, A k i * A k j) * (z i * conj (z j)).re) := by
    ext i j
    change (∑ k, star (Q k i) * Q k j) = _
    simp only [star_trivial,Fintype.sum_sum_type,Q,
      Sum.elim_inl,Sum.elim_inr,← Finset.sum_add_distrib,Finset.sum_mul,mul_re,conj_re,conj_im]
    exact Finset.sum_congr rfl fun k _ => by ring
  exact gram ▸ Matrix.PosDef.conjTranspose_mul_self Q inj

/-- The binomial kernel with arbitrary nonzero complex column phases. -/
theorem binomial_posDef (b : ℕ) (z : Fin b → ℂ) (hz : ∀ i, z i ≠ 0) :
    Matrix.PosDef (fun i j : Fin b => (((i:ℕ)+(j:ℕ)).choose j : ℝ) * (z i * conj (z j)).re) := by
  let A : Matrix (Fin b) (Fin b) ℝ := fun k i => ((i:ℕ).choose k:ℝ)
  have upper : A.IsUpperTriangular := fun i j h => by
    change ((j:ℕ).choose (i:ℕ):ℝ) = 0
    exact_mod_cast Nat.choose_eq_zero_of_lt (show (j : ℕ) < (i : ℕ) from h)
  have det : A.det = 1 := by simp [det_of_isUpperTriangular upper,A]
  have vandermonde (i j : Fin b) : ∑ k, A k i*A k j = (((i:ℕ)+(j:ℕ)).choose j:ℝ) := by
    change (∑ k : Fin b, ((i:ℕ).choose (k:ℕ):ℝ)*((j:ℕ).choose (k:ℕ):ℝ)) = _
    have sum : ∑ k : Fin b, (i:ℕ).choose k * (j:ℕ).choose k = ((i:ℕ)+(j:ℕ)).choose j := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (i:ℕ).choose k * (j:ℕ).choose k),Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      calc
        _ = ∑ k ∈ Finset.range ((j:ℕ)+1), (i:ℕ).choose k * (j:ℕ).choose k := by
          symm
          apply Finset.sum_subset (Finset.range_mono j.isLt)
          intro k _ h
          rw [Nat.choose_eq_zero_of_lt (show (j : ℕ) < k by simpa [Finset.mem_range] using h),mul_zero]
        _ = _ := Finset.sum_congr rfl fun k hk => by rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hk)]
    exact_mod_cast sum
  simpa only [vandermonde] using posDef A (det ▸ one_ne_zero) z hz

end Waterdrop.PhasedGram
