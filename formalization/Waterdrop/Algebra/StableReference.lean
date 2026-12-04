module

public import Waterdrop.Algebra.ReducedBlocks
public import Waterdrop.Algebra.ReferenceTail

/-! Coefficientwise cancellation of the real nodal divisor in the stable
reference of Appendix C. The geometric truncation and the Hermite jet may
have different lengths. -/

@[expose] public noncomputable section
namespace Waterdrop.StableReference
open Polynomial Finset HermiteJet
open scoped Polynomial

variable {K : Type*} [Field K]

def jetTerm (B A G R : K[X]) (L j : ℕ) : K[X] :=
  if j ≤ L then block B A G R j else 0

def numerator (B A F G R : K[X]) (L j : ℕ) : K[X] :=
  (R*A^j - jetTerm B A G R L j * F^(j+1)) /ₘ B

theorem clear_term {B A F G : K[X]} (R : K[X]) (L j : ℕ)
    (hB : B.Monic) (inverse : B ∣ F*G-1) (power : B ∣ A^(L+1)) :
    B*numerator B A F G R L j = R*A^j - jetTerm B A G R L j * F^(j+1) := by
  have d : B ∣ R*A^j - jetTerm B A G R L j * F^(j+1) := by
    by_cases hj : j ≤ L
    · rw [jetTerm,ite_eq_left hj,← neg_sub]
      exact dvd_neg.mpr (ReducedBlocks.reduced_congruence inverse (R*A^j) (j+1))
    · rw [jetTerm,ite_eq_right hj,zero_mul,sub_zero]
      exact dvd_mul_of_dvd_right (power.trans (pow_dvd_pow A (by omega))) R
  obtain ⟨q,hq⟩ := d
  rw [numerator,hq,mul_divByMonic_cancel_left _ hB]

def coefficient (B A F G R : K[X]) (L j : ℕ) (w : K) : K :=
  (numerator B A F G R L j).eval w / F.eval w ^ (j+1)

/-- Away from B and F the cleared coefficient has precisely the original
Taylor term minus the matching Hermite remainder. -/
theorem coefficient_eq {B A F G : K[X]} (R : K[X]) (L j : ℕ) (w : K)
    (hB : B.Monic) (inverse : B ∣ F*G-1) (power : B ∣ A^(L+1))
    (bw : B.eval w ≠ 0) (fw : F.eval w ≠ 0) :
    coefficient B A F G R L j w =
      R.eval w / B.eval w * (A.eval w^j / F.eval w^(j+1)) - (jetTerm B A G R L j).eval w / B.eval w := by
  have h := congrArg (eval w) (clear_term R L j hB inverse power)
  simp only [eval_mul,eval_sub,eval_pow] at h
  unfold coefficient
  field_simp [bw,fw]
  linear_combination h

theorem sum_jetTerm (B A G R : K[X]) {L b : ℕ} (hb : L+1 ≤ b) (w t : K) :
    ∑ j ∈ range b, t^j * (jetTerm B A G R L j).eval w = ((jet B A G R L).eval (C t)).eval w := by
  rw [← sum_subset (range_mono hb) (fun j _ h => by
    have hj : ¬j≤L := by simpa only [mem_range,Nat.lt_succ_iff] using h
    simp [jetTerm,hj])]
  simp only [jet,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
  exact sum_congr rfl fun j hj => by rw [jetTerm,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj)),mul_comm]

/-- Stable reference with its logarithmic coefficient. Only F occurs in
the denominators, including at every zero of B. -/
def form (B A F G R : K[X]) (L b : ℕ) (g t w : K) : K :=
  (∑ j ∈ range b, t^j * coefficient B A F G R L j w) + t^(L-1)*(g*F.derivative.eval w/F.eval w)

theorem form_eq {B A F G : K[X]} (R : K[X]) {L b : ℕ} (hb : L+1 ≤ b) (g t w : K)
    (hB : B.Monic) (inverse : B ∣ F*G-1) (power : B ∣ A^(L+1))
    (bw : B.eval w ≠ 0) (fw : F.eval w ≠ 0) :
    form B A F G R L b g t w =
      (R.eval w/B.eval w)*(∑ j ∈ range b, t^j*A.eval w^j/F.eval w^(j+1)) -
      ((jet B A G R L).eval (C t)).eval w/B.eval w +
      (g*t^(L-1))*(F.derivative.eval w/F.eval w) := by
  unfold form
  simp_rw [coefficient_eq R L _ w hB inverse power bw fw]
  have distr (j : ℕ) : t^j * (R.eval w/B.eval w*(A.eval w^j/F.eval w^(j+1)) -
      (jetTerm B A G R L j).eval w/B.eval w) =
      R.eval w/B.eval w*(t^j*A.eval w^j/F.eval w^(j+1)) - (t^j*(jetTerm B A G R L j).eval w)/B.eval w := by ring
  simp only [distr,sum_sub_distrib,← mul_sum,← sum_div,sum_jetTerm _ _ _ _ hb]
  ring

/-- (C.1) with the actual cleared reference and Hermite coefficients. -/
theorem difference {B A F G : K[X]} (R : K[X]) {L b : ℕ} (hb : L+1 ≤ b) (g t w : K)
    (hB : B.Monic) (inverse : B ∣ F*G-1) (power : B ∣ A^(L+1)) (bw : B.eval w ≠ 0)
    (fw : F.eval w ≠ 0) (pw : F.eval w - t*A.eval w ≠ 0) :
    let p := F.eval w-t*A.eval w
    let dp := F.derivative.eval w-t*A.derivative.eval w
    (R.eval w/(B.eval w*p) - ((jet B A G R L).eval (C t)).eval w/B.eval w +
      (g*t^(L-1))*(dp/p)) - form B A F G R L b g t w =
      t^b*R.eval w*A.eval w^b/(B.eval w*F.eval w^b*p) +
      (g*t^(L-1))*(t*(A.eval w*F.derivative.eval w-A.derivative.eval w*F.eval w)/(F.eval w*p)) := by
  rw [form_eq R hb g t w hB inverse power bw fw]
  exact ReferenceTail.reference_difference _ _ _ _ _ _ _ _ _ b fw pw

end Waterdrop.StableReference
