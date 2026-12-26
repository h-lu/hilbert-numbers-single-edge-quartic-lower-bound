module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic

/-! Total-degree bounds for a partial derivative, an affine line restriction
and inclusion of a univariate polynomial as one coordinate. -/

@[expose] public noncomputable section
namespace Waterdrop.RestrictionDegree
open MvPolynomial
open scoped Polynomial

theorem partial_le {R ι : Type*} [CommSemiring R] (i : ι) (P : MvPolynomial ι R) :
    (pderiv i P).totalDegree ≤ P.totalDegree-1 := by
  classical
  apply Finset.sup_le
  intro m hm
  have nz := mem_support_iff.mp hm
  rw [coeff_pderiv] at nz
  have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul nz))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h
  simp at h
  omega

theorem affine_line_le {R : Type*} [CommSemiring R] (v : Fin 2 → R[X])
    (hv : ∀ i, (v i).natDegree≤1) (P : MvPolynomial (Fin 2) R) :
    (eval₂Hom Polynomial.C v P).natDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have h := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h
  simp only [eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_two]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add
    (Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (hv 0)).trans_eq (Nat.mul_one _)))
    (Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (hv 1)).trans_eq (Nat.mul_one _)))).trans h)

theorem include_le {R ι : Type*} [CommSemiring R] [Nontrivial R] (i : ι) (P : R[X]) :
    ((Polynomial.eval₂RingHom C (X i)) P).totalDegree ≤ P.natDegree := by
  classical
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow,map_sum]
  apply totalDegree_finsetSum_le
  intro j hj
  simp only [map_mul,map_pow,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
  exact (totalDegree_mul ..).trans (by simpa using Polynomial.le_natDegree_of_mem_supp j hj)

/-- Reading degree n on a line through the origin evaluates precisely the
degree-n homogeneous component at the direction vector. -/
theorem line_coeff {R ι : Type*} [CommSemiring R] (v : ι→R) (n : ℕ) (P : MvPolynomial ι R) :
    (eval₂Hom Polynomial.C (fun i => Polynomial.C (v i)*Polynomial.X) P).coeff n=
      eval v (homogeneousComponent n P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => simp only [map_add,Polynomial.coeff_add,hp,hq]
  | monomial d a =>
    have h := homogeneousComponent_of_mem (m:=n) (isHomogeneous_monomial a (rfl : d.degree=d.degree))
    rw [h,eval₂Hom_monomial]
    have constants : (∏ i ∈ d.support, Polynomial.C (v i)^d i)=Polynomial.C (∏ i ∈ d.support, v i^d i) := by simp
    simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,constants,← mul_assoc,
      ← map_mul,Polynomial.coeff_C_mul_X_pow,← Finsupp.degree_apply]
    split <;> simp [eval_monomial,Finsupp.prod]

end Waterdrop.RestrictionDegree
