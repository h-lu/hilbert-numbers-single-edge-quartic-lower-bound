module

public import Waterdrop.Dynamics.OvalFlight

@[expose] public section

/-! Exact polynomial one-forms in a speed-weighted Hamiltonian family.
The identities hold on the physical trajectory, for arbitrary rational
potentials and without dividing by the speed. -/

noncomputable section
namespace Waterdrop
open Set MeasureTheory MvPolynomial Hilbert16Target

namespace Family

def addPotential (A : Family) (P : QPoly) : Family :=
  { A with U := A.U-A.S*pderiv 1 P, V := A.V+A.S*pderiv 0 P }

def translate (A : Family) (s t : ℚ) : Family :=
  { A with U := A.U+C s, V := A.V+C t }

/-- Changing the two perturbing components preserves the polynomial
vector field at parameter zero. -/
theorem field_zero_congr {A B : Family} (h : B.H=A.H) (s : B.S=A.S) :
    B.field 0=A.field 0 := by
  funext i
  simp [field,drift,h,s]

/-- The increment of the physical energy rate is the time derivative of
the polynomial potential along the unperturbed solution. -/
theorem potential_along (A : Family) (P : QPoly) {γ : ℝ→Plane} {t : ℝ}
    (sol : HasDerivAt γ (fieldValue (A.field 0) (γ t)) t) :
    HasDerivAt (fun u => atPoint P (γ u))
      (atPoint (A.addPotential P).ratePoly (γ t)-atPoint A.ratePoly (γ t)) t := by
  convert atPoint_along P sol using 1
  rw [unperturbed_value]
  simp [addPotential,ratePoly,atPoint,toReal]
  ring

/-- The increment on a whole flight is exactly the difference of its two
potential readings. In particular every closed flight has zero increment. -/
theorem potential_increment (A : Family) (P : QPoly) {γ : ℝ→Plane} {T : ℝ}
    (sol : ∀ t, HasDerivAt γ (fieldValue (A.field 0) (γ t)) t) :
    (∫ t in 0..T, atPoint (A.addPotential P).ratePoly (γ t))-
      (∫ t in 0..T, atPoint A.ratePoly (γ t))=atPoint P (γ T)-atPoint P (γ 0) := by
  have cont := continuous_iff_continuousAt.mpr fun t => (sol t).continuousAt
  have integ (Q : QPoly) : IntervalIntegrable (fun t => atPoint Q (γ t)) volume 0 T :=
    ((smooth_atPoint Q).continuous.comp cont).intervalIntegrable ..
  rw [← intervalIntegral.integral_sub (integ _) (integ _)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => A.potential_along P (sol t))
    ((integ _).sub (integ _))

/-- Primitive of the exact correction in Appendix E. -/
def powerPotential (a : ℕ) (k : ℚ) : QPoly :=
  C (k/(a+1)) * (X 1^(a+1)-X 0^(a+1))

theorem powerPotential_partials (a : ℕ) (k : ℚ) :
    pderiv 0 (powerPotential a k) = -(C k * X 0^a) ∧
      pderiv 1 (powerPotential a k) = C k * X 1^a := by
  have scaled : C (k/((a:ℚ)+1)) * ((a:QPoly)+1)=C k := by
    rw [← map_natCast (C : ℚ →+* QPoly),← map_one (C : ℚ →+* QPoly),← map_add,← map_mul]
    congr 1
    exact div_mul_cancel₀ _ (by positivity)
  constructor
  · simp [powerPotential,pderiv_X]
    linear_combination X 0 ^ a * scaled
  · simp [powerPotential,pderiv_X]
    linear_combination X 1 ^ a * scaled

/-- Actual perturbing components after adding k S times (-y^a,-x^a). -/
def powerCorrection (A : Family) (a : ℕ) (k : ℚ) : Family :=
  { A with U := A.U-C k*A.S*X 1^a, V := A.V-C k*A.S*X 0^a }

theorem powerCorrection_eq (A : Family) (a : ℕ) (k : ℚ) :
    A.powerCorrection a k=A.addPotential (powerPotential a k) := by
  obtain ⟨x,y⟩ := powerPotential_partials a k
  simp [powerCorrection,addPotential,x,y,mul_left_comm,mul_comm,sub_eq_add_neg]

theorem powerCorrection_closed (A : Family) (a : ℕ) (k : ℚ) {γ : ℝ→Plane} {T : ℝ}
    (sol : ∀ t, HasDerivAt γ (fieldValue (A.field 0) (γ t)) t) (closed : γ T=γ 0) :
    (∫ t in 0..T, atPoint (A.powerCorrection a k).ratePoly (γ t))=∫ t in 0..T, atPoint A.ratePoly (γ t) := by
  have id := A.potential_increment (powerPotential a k) sol (T := T)
  rw [closed,sub_self,← powerCorrection_eq] at id
  exact sub_eq_zero.mp id

end Family
end Waterdrop
