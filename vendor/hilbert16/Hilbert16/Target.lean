module

public import Mathlib

-- Adapted for Lean 4.36 module visibility. See vendor/PROVENANCE.md.
set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Hilbert16Target

abbrev Plane := Fin 2 → ℝ
abbrev PolynomialVectorField := Fin 2 → MvPolynomial (Fin 2) ℝ

def fieldValue (X : PolynomialVectorField) (x : Plane) : Plane :=
  fun i => MvPolynomial.eval x (X i)

def divergence (X : PolynomialVectorField) (x : Plane) : ℝ :=
  ∑ i : Fin 2, MvPolynomial.eval x (MvPolynomial.pderiv i (X i))

def PeriodicSolution (X : PolynomialVectorField) (γ : ℝ → Plane) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧
  (∀ t, HasDerivAt γ (fieldValue X (γ t)) t) ∧ ∃ s t, γ s ≠ γ t

def PeriodicOrbit (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  ∃ (γ : ℝ → Plane) (T : ℝ), PeriodicSolution X γ T ∧ Set.range γ = O

def IsolatedOrbit (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  ∃ U : Set Plane, IsOpen U ∧ O ⊆ U ∧
    ∀ O' : Set Plane, PeriodicOrbit X O' → O' ⊆ U → O' = O

/-- For a planar periodic orbit the transverse multiplier is the exponential
of the divergence integral over the period. -/
def HyperbolicLimitCycle (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  IsolatedOrbit X O ∧ ∃ (γ : ℝ → Plane) (T : ℝ),
    PeriodicSolution X γ T ∧ Set.range γ = O ∧
    (∫ t in (0 : ℝ)..T, divergence X (γ t)) ≠ 0

/-- 2.221004, expressed exactly as a rational real exponent. -/
def exponent : ℝ := (555251 : ℝ) / 250000

/-- Finite witnesses for the asymptotic Hilbert-number lower bound. -/
def MainClaim : Prop :=
  ∃ (c : ℝ) (D₀ : ℕ), 0 < c ∧ ∀ D : ℕ, D₀ ≤ D →
    ∃ (X : PolynomialVectorField) (k : ℕ) (O : Fin k → Set Plane),
      (∀ i, (X i).totalDegree ≤ D) ∧
      c * (D : ℝ) ^ exponent ≤ (k : ℝ) ∧
      Function.Injective O ∧ ∀ j, HyperbolicLimitCycle X (O j)

end Hilbert16Target
