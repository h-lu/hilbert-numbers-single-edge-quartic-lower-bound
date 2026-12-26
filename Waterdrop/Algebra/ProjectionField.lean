module

public import Waterdrop.Algebra.CoefficientFields
public import Waterdrop.Algebra.RealAxis

/-! Coefficient-field descent for the *whole* bivariate projection (3.2),
including monic Hermite remainders, spatial division and the common logarithm. -/

@[expose] public noncomputable section
namespace Waterdrop.ProjectionField
open Polynomial CoefficientFields ResidueWeights Projection HermiteJet
open scoped Polynomial

theorem lifted_mem {S : Subfield ℝ} {p : ℝ[X]} (hp : p ∈ polynomials S) :
    lift p ∈ polynomials (complexify S) := by
  apply (coeff_iff _ _).mpr
  intro i
  rw [lift,coeff_map]
  exact ofReal_mem ((coeff_iff _ _).mp hp i)

private theorem coordinates_mem {S : Subfield ℝ} {p : ℂ[X]} (hp : p ∈ polynomials (complexify S)) :
    realPart p ∈ polynomials S ∧ imag p ∈ polynomials S := by
  constructor
  · exact (coeff_iff _ _).mpr fun i => ((coeff_iff _ _).mp hp i).1
  · exact (coeff_iff _ _).mpr fun i => ((coeff_iff _ _).mp hp i).2

/-- Simultaneous field control on all spatial coefficients of the speed,
its derivative and the real differential numerator. -/
theorem all_coeff_mem {S : Subfield ℝ} {A B R : ℝ[X]} {F G : ℂ[X]} {c : ℝ}
    (ha : A ∈ polynomials S) (hb : B ∈ polynomials S) (monic : B.Monic)
    (hr : R ∈ polynomials S) (hf : F ∈ polynomials (complexify S))
    (hg : G ∈ polynomials (complexify S)) (hc : c ∈ S) (L : ℕ) (i : ℕ) :
    (speed A F).coeff i ∈ polynomials S ∧ (speedDerivative A F).coeff i ∈ polynomials S ∧
    (RealAxis.projected A B R F G c L).coeff i ∈ polynomials S := by
  let P := polynomials S
  let T := liftsRing P.subtype
  let K := polynomials (complexify S)
  have const {x : ℝ[X]} (hx : x ∈ P) : C x ∈ T :=
    (lifts_iff_liftsRing _ _).mp (C_mem_lifts P.subtype ⟨x,hx⟩)
  have var : (X : ℝ[X][X]) ∈ T := (lifts_iff_liftsRing _ _).mp (X_mem_lifts P.subtype)
  have quad {x y z : ℝ[X]} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) : quadratic x y z ∈ T := by
    unfold quadratic
    rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial]
    exact T.add_mem (T.add_mem (const hx) (T.mul_mem (const hy) (T.pow_mem var 1)))
      (T.mul_mem (const hz) (T.pow_mem var 2))
  obtain ⟨reF,imF⟩ := coordinates_mem hf
  have zeroTerm := P.add_mem (P.pow_mem reF 2) (P.pow_mem imF 2)
  have linearTerm := P.mul_mem (P.mul_mem (P.neg_mem (ofNat_mem P 2)) ha) reF
  have square := P.pow_mem ha 2
  have speedMem : speed A F ∈ T := quad zeroTerm linearTerm square
  have derivMem : speedDerivative A F ∈ T := quad (derivative_mem S zeroTerm)
    (derivative_mem S linearTerm) (derivative_mem S square)
  have jetMem : imaginaryJet A B G R L ∈ T := by
    apply T.sum_mem
    intro j _
    have before := K.mul_mem (K.mul_mem (lifted_mem hr) (K.pow_mem (lifted_mem ha) j))
      (K.pow_mem hg (j+1))
    have rem := (division_mem (complexify S) before (lifted_mem hb) (monic.map Complex.ofRealHom)).1
    exact T.mul_mem (const (coordinates_mem rem).2) (T.pow_mem var j)
  have raw : RealAxis.raw A B R F G L ∈ T :=
    T.sub_mem (T.neg_mem (const (P.mul_mem hr imF))) (T.mul_mem speedMem jetMem)
  have logTerm : C (C (c/2)) * (X^(L-1)*speedDerivative A F) ∈ T := T.mul_mem
    (const (C_mem S (S.div_mem hc (ofNat_mem S 2)))) (T.mul_mem (T.pow_mem var _) derivMem)
  have nth {v : ℝ[X][X]} (h : v ∈ T) := (subring_coeff_iff P v).mp h i
  refine ⟨nth speedMem,nth derivMem,?_⟩
  rw [RealAxis.projected_coeff]
  exact P.add_mem (division_mem S (nth raw) hb monic).2 (nth logTerm)

end Waterdrop.ProjectionField
