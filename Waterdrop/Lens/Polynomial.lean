module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Tactic

/-! Rational physical coordinates in (D.1)–(D.2). The congruence used by
both components of Lemma D.1 is an identity over a general field. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens
open MvPolynomial

def slope (a : ℚ) (k : ℕ) := ((1+a)^k-(1-a)^k)/(2*a)

def secant (a : ℚ) (k : ℕ) (z : ℚ) := (1-a)^k+slope a k*(z-(1-a))

theorem secant_ends {a : ℚ} (ha : a ≠ 0) (k : ℕ) :
    secant a k (1-a) = (1-a)^k ∧ secant a k (1+a) = (1+a)^k := by
  constructor
  · simp [secant]
  · unfold secant slope
    field_simp
    ring

structure Parameters where
  m : ℕ
  d : ℕ
  α : ℚ
  θ : ℚ

namespace Parameters
abbrev Poly := MvPolynomial (Fin 2) ℚ

def z (p : Parameters) : Poly := 1+C p.α*X 0
def line (p : Parameters) (k : ℕ) : Poly :=
  C ((1-p.α)^k)+C (slope p.α k)*(p.z-C (1-p.α))
def β (p : Parameters) : ℚ := p.m.choose 2*p.α^2
def Y (p : Parameters) : Poly := p.line p.m+C p.β*X 1
def Δ (p : Parameters) : Poly :=
  C p.β⁻¹*(p.Y+C p.θ*p.Y^p.d - (p.z^p.m+C p.θ*p.line (p.m*p.d)))
def H (p : Parameters) : Poly := -(X 1)*p.Δ

theorem eval_line (p : Parameters) (k : ℕ) (x y : ℚ) :
    eval ![x,y] (p.line k) = secant p.α k (1+p.α*x) := by simp [line,z,secant]

theorem eval_energy (p : Parameters) (x y : ℚ) :
    eval ![x,y] p.H = -y*eval ![x,y] p.Δ := by simp [H]

theorem vertex {p : Parameters} (ha : p.α ≠ 0) {x : ℚ} (hx : x = -1 ∨ x = 1) :
    eval ![x,0] p.Δ = 0 ∧ eval ![x,0] p.H = 0 := by
  have edge (k : ℕ) : secant p.α k (1+p.α*x) = (1+p.α*x)^k := by
    rcases hx with rfl|rfl
    · simpa [sub_eq_add_neg] using (secant_ends ha k).1
    · simpa using (secant_ends ha k).2
  simp [Δ,Y,eval_line,edge,z,pow_mul,eval_energy]

end Parameters

section Trace
variable {K : Type*} [Field K]

/-- Exact unreduced identity. On the curve the right side vanishes.
Writing m+1,d+1 here handles the two derivatives without truncated
subtraction in their powers. -/
theorem trace_congruence (m d : ℕ) (z Y θ j₁ j₀ V : K) :
    let M : K := m+1
    let D : K := d+1
    let Pc := Y+θ*Y^(d+1)
    let Gc := z^(m+1)+θ*(j₁*z+j₀)
    let Pc' := 1+θ*D*Y^d
    let Gc' := M*z^m+θ*j₁
    let low := ((1-M)*j₁*z-M*j₀)*V
    Gc'*(z*V)-M*Pc'*(Y*V)-θ*(M*(1-D)*V*Y^(d+1)+low) = -M*V*(Pc-Gc) := by
  dsimp only
  simp only [pow_succ]
  ring

/-- The actual lifted trace, before θ is sent to zero. Coefficients of
the two form components may contain 1/θ. -/
theorem shifted_trace (m d : ℕ) (z Y θ j₁ j₀ V : K)
    (curve : Y+θ*Y^(d+1) = z^(m+1)+θ*(j₁*z+j₀)) (hθ : θ ≠ 0)
    (hn : ((m:K)+1)*(1-((d:K)+1)) ≠ 0) :
    let M : K := m+1
    let D : K := d+1
    let Pc' := 1+θ*D*Y^d
    let Gc' := M*z^m+θ*j₁
    let low := ((1-M)*j₁*z-M*j₀)*V
    let divisor := M*(1-D)
    Pc' * ((-M*Y*V/θ-low)/divisor) + Gc'*(z*V/(θ*divisor)) =
      V*Y^(d+1) - θ*D*Y^d*low/divisor := by
  dsimp only
  have he := trace_congruence m d z Y θ j₁ j₀ V
  dsimp only at he
  rw [curve,sub_self,mul_zero] at he
  set den := ((m:K)+1)*(1-((d:K)+1))
  field_simp [hθ,hn]
  linear_combination he

end Trace

/-- Total degree after energy substitution in a finite input expansion. -/
theorem substituted_degree {R ι : Type*} [CommSemiring R]
    (coeff : ℕ → MvPolynomial ι R) (H : MvPolynomial ι R) (σinv : R)
    (powers : Finset ℕ) (p E : ℕ) (hH : H.totalDegree ≤ E)
    (hbudget : ∀ i ∈ powers, (coeff i).totalDegree+i*E ≤ p) :
    (∑ i ∈ powers, coeff i * (C σinv * H)^i).totalDegree ≤ p := by
  apply totalDegree_finsetSum_le
  intro i hi
  have hb : (C σinv*H).totalDegree ≤ E := by
    exact (totalDegree_mul ..).trans (by simpa using hH)
  calc
    _ ≤ (coeff i).totalDegree + ((C σinv*H)^i).totalDegree := totalDegree_mul ..
    _ ≤ (coeff i).totalDegree + i*E := by
      apply Nat.add_le_add_left
      exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hb)
    _ ≤ p := hbudget i hi

end Waterdrop.Lens
