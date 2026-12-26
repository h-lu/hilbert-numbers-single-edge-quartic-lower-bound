module

public import Waterdrop.Algebra.FactorExceptions
public import Waterdrop.Dynamics.ExactCorrection

@[expose] public section

/-! Common irreducible factors over the complex plane in Appendix E.3.
The equilibrium pair is obtained from the two actual components of the
real polynomial field by extending coefficients to ℂ. -/

noncomputable section
namespace Waterdrop
open MvPolynomial Set

def complexify : QPoly →+* MvPolynomial (Fin 2) ℂ := MvPolynomial.map (algebraMap ℚ ℂ)

theorem complexify_injective : Function.Injective complexify :=
  MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective

namespace Family

/-- Arbitrarily small rational shifts with relatively prime complex
perturbation components, including the case of a constant initial component. -/
theorem coprime_translations (A : Family) {δ : ℝ} (dp : 0<δ) :
    ∃ s t : ℚ, 0<(s:ℝ) ∧ (s:ℝ)<δ ∧ 0<(t:ℝ) ∧ (t:ℝ)<δ ∧
      complexify (A.translate s t).U≠0 ∧
      IsRelPrime (complexify (A.translate s t).U) (complexify (A.translate s t).V) := by
  simpa [translate,complexify] using FactorExceptions.small_rational_shifts
    ((C : ℂ →+* MvPolynomial (Fin 2) ℂ).comp (algebraMap ℚ ℂ)) (complexify A.U) (complexify A.V) dp

def complexField (A : Family) (ε : ℝ) (j : Fin 2) :=
  MvPolynomial.map (algebraMap ℝ ℂ) (A.field ε j)

theorem complexField_eq (A : Family) (ε : ℝ) (j : Fin 2) :
    A.complexField ε j=complexify (A.drift j)+C (ε:ℂ)*complexify (A.perturbation j) := by
  simp only [complexField,field,toReal,complexify,map_add,map_mul,map_C,map_map]
  rfl

/-- The determinant of drift and perturbation is the speed times the
energy-rate polynomial, including its sign. -/
theorem drift_determinant (A : Family) :
    A.drift 0*A.V-A.drift 1*A.U=A.S*A.ratePoly := by
  simp [drift,ratePoly]
  ring

/-- Except at finitely many real parameters, the two equilibrium
equations have no nonconstant common factor over ℂ. -/
theorem exceptional_parameters (A : Family) (speed : A.S≠0) (rate : A.ratePoly≠0)
    (rel : IsRelPrime (complexify A.U) (complexify A.V)) :
    {ε : ℝ | ¬IsRelPrime (A.complexField ε 0) (A.complexField ε 1)}.Finite := by
  have fixed : complexify (A.drift 0)*complexify A.V-complexify (A.drift 1)*complexify A.U≠0 := by
    rw [← map_mul,← map_mul,← map_sub,A.drift_determinant]
    exact fun eq => mul_ne_zero speed rate (complexify_injective ((map_zero complexify).symm ▸ eq))
  have bad := FactorExceptions.affine_exceptions ((C : ℂ →+* MvPolynomial (Fin 2) ℂ).comp (algebraMap ℝ ℂ))
    (complexify (A.drift 0)) (complexify (A.drift 1)) (complexify A.U) (complexify A.V) rel fixed
  simpa only [complexField_eq,perturbation,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
    RingHom.comp_apply,Complex.coe_algebraMap] using bad

theorem small_coprime_fields (A : Family) (speed : A.S≠0) (rate : A.ratePoly≠0)
    (rel : IsRelPrime (complexify A.U) (complexify A.V)) :
    ∃ ε₀>0, ∀ ε∈Ioo 0 ε₀, IsRelPrime (A.complexField ε 0) (A.complexField ε 1) := by
  obtain ⟨d,dp,good⟩ := FactorExceptions.positive_gap (A.exceptional_parameters speed rate rel)
  exact ⟨d,dp,fun ε hε => not_not.mp (good ε hε)⟩

end Family
end Waterdrop
