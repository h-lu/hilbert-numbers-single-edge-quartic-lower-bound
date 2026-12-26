module

public import Mathlib

/-! Loss of the highest total degree in an affine pencil of multivariate
polynomials over a field. -/

@[expose] public noncomputable section
namespace Waterdrop.AffineDegree
open MvPolynomial Set

variable {ι K : Type*} [Field K]

/-- At most one scalar cancels the leading degree of the direction. -/
theorem drop_subsingleton (F P : MvPolynomial ι K) (np : P≠0) :
    {k : K | (F-C k*P).totalDegree<P.totalDegree}.Subsingleton := by
  intro s hs t ht
  by_contra ne
  have cs : (C (t-s) : MvPolynomial ι K)≠0 := fun eq => sub_ne_zero.mpr (Ne.symm ne) ((C_injective ι K) (by simpa using eq))
  have id : C (t-s)*P=(F-C s*P)-(F-C t*P) := by rw [map_sub]; ring
  have bound := totalDegree_sub (F-C s*P) (F-C t*P)
  rw [← id,totalDegree_mul_of_isDomain cs np,totalDegree_C,zero_add] at bound
  exact (lt_irrefl _) (bound.trans_lt (max_lt hs ht))

theorem degree_of_no_drop (F P : MvPolynomial ι K) (k : K) (good : P.totalDegree≤(F-C k*P).totalDegree) :
    (F-C k*P).totalDegree=max F.totalDegree P.totalDegree := by
  have cap : (C k*P).totalDegree≤P.totalDegree := by simpa using totalDegree_mul (C k) P
  have upper := (totalDegree_sub F (C k*P)).trans (max_le_max_left _ cap)
  rcases le_total F.totalDegree P.totalDegree with h|h
  · exact upper.antisymm (max_le (h.trans good) good)
  · have le := totalDegree_add (F-C k*P) (C k*P)
    rw [sub_add_cancel] at le
    exact upper.antisymm (max_le (le.trans (max_le le_rfl (cap.trans good))) good)

/-- The exact maximum holds for an affine polynomial pencil away from a
finite exceptional set, including the case of zero slope. -/
theorem finite_exceptions (F P : MvPolynomial ι K) :
    {k : K | (F+C k*P).totalDegree≠max F.totalDegree P.totalDegree}.Finite := by
  by_cases np : P=0
  · simp [np]
  apply (drop_subsingleton F (-P) (neg_ne_zero.mpr np)).finite.subset
  intro k bad
  change (F-C k*(-P)).totalDegree<(-P).totalDegree
  apply lt_of_not_ge
  intro good
  apply bad
  simpa using degree_of_no_drop F (-P) k good

/-- Addition of a scalar preserves total degree, also when the degree is zero. -/
theorem translate_degree (F : MvPolynomial ι K) (s : K) : (F+C s).totalDegree=F.totalDegree := by
  by_cases pos : 0<F.totalDegree
  · exact totalDegree_add_eq_left_of_totalDegree_lt (by simpa using pos)
  · have h := totalDegree_add F (C s)
    simp only [totalDegree_C] at h
    omega

end Waterdrop.AffineDegree
