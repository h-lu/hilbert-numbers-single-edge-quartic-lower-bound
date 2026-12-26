module

public import Waterdrop.Allocation.Integer
public import Waterdrop.Allocation.Coefficient
public import Waterdrop.Dynamics.Field
public import PlanarDynamics.NestTransport
public import SmoothFirstReturn

@[expose] public section

/-! The frozen target of Theorem 1.1. Its definitions have no assertion of
inhabitance. Physical cycles use the signed section, the least positive hit
and the integral curve of the two actual real polynomial components. -/

noncomputable section
namespace Waterdrop
open Set Filter Hilbert16Target PlanarDynamics
open scoped Topology

def lensSet (bottom : ℝ → ℝ) : Set Plane :=
  {z | z 0 ∈ Ioo (-1:ℝ) 1 ∧ bottom (z 0) < z 1 ∧ z 1 < 0}

def energyOval (A : Family) (bottom : ℝ → ℝ) (h : ℝ) : Set Plane :=
  {z ∈ lensSet bottom | atPoint A.H z = h}

def RegularOval (A : Family) (h : ℝ) (O : Set Plane) : Prop :=
  PeriodicOrbit (A.field 0) O ∧ Nonempty (Circle ≃ₜ O) ∧
    ∀ z ∈ O, atPoint A.H z = h ∧
      (atPoint (MvPolynomial.pderiv 0 A.H) z ≠ 0 ∨ atPoint (MvPolynomial.pderiv 1 A.H) z ≠ 0)

structure PeriodLens (A : Family) (bottom : ℝ → ℝ) (center : Plane) : Prop where
  smooth_bottom : ContDiffOn ℝ 2 bottom (Icc (-1) 1)
  endpoints : bottom (-1) = 0 ∧ bottom 1 = 0
  negative : ∀ x ∈ Ioo (-1:ℝ) 1, bottom x < 0
  center_mem : center ∈ lensSet bottom
  center_fixed : fieldValue (A.field 0) center = 0
  positive : ∀ z ∈ lensSet bottom, 0 < atPoint A.H z
  boundary_zero : ∀ z ∈ frontier (lensSet bottom), atPoint A.H z = 0
  strict_max : ∀ z ∈ lensSet bottom, z ≠ center → atPoint A.H z < atPoint A.H center
  levels : ∀ h ∈ Ioo 0 (atPoint A.H center), RegularOval A h (energyOval A bottom h)

def SpeedPositive (A : Family) (region : Region) (bottom : ℝ → ℝ) : Prop :=
  match region with
  | .plane => ∀ z, 0 < atPoint A.S z
  | .closedLens => ∀ z ∈ closure (lensSet bottom), 0 < atPoint A.S z

def equilibria (X : PolynomialVectorField) : Set Plane := {z | fieldValue X z = 0}

/-- A planar nondegenerate saddle has determinant of its linearization < 0. -/
def Saddle (X : PolynomialVectorField) (z : Plane) : Prop :=
  z ∈ equilibria X ∧
    (Matrix.det (fun i j : Fin 2 => MvPolynomial.eval z (MvPolynomial.pderiv j (X i)))) < 0

/-- Actual transverse return, measured on its own signed section. -/
def HyperbolicReturn (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  ∃ (S : Hilbert16.SeparatrixGap.SignedSection) (U : Set ℝ)
      (path : ℝ → ℝ → Plane) (τ : ℝ → ℝ) (a : ℝ),
    QuarticCompanion.IsSignedReturn X S U path τ ∧ a ∈ U ∧
    S.coordinate (path a (τ a)) = a ∧
    |deriv (fun y => S.coordinate (path y (τ y))) a| ≠ 1 ∧ O = path a '' Icc 0 (τ a)

theorem HyperbolicReturn.limitCycle {X O} (h : HyperbolicReturn X O) :
    HyperbolicLimitCycle X O := by
  obtain ⟨S,U,path,τ,a,h,ha,hfix,hmul,rfl⟩ := h
  exact QuarticCompanion.hyperbolicCycle_of_firstReturn X S h.transverse U h.open_domain
    h.input_range path τ h.time_regular h.endpoint_regular h.first h.starts h.solves a ha hfix
    (fun eq => hmul (by rw [eq, abs_one]))

def FieldDegree (X : PolynomialVectorField) := max (X 0).totalDegree (X 1).totalDegree

/-- At a positive parameter the same equilibrium lies in all bounded
interiors. The two saddles lie in the exterior of each selected orbit. -/
def NestAt {ι : Type*} (r : Region) (D : ℕ) (X : PolynomialVectorField)
    (O : ι → Set Plane) : Prop :=
  Function.Injective O ∧ (∀ i, HyperbolicReturn X (O i)) ∧
  ∃ q a b : Plane, q ∈ equilibria X ∧ q ≠ a ∧ q ≠ b ∧ a ≠ b ∧ Saddle X a ∧ Saddle X b ∧
    OneNest q O ∧
    (∀ i, equilibria X ∩ connectedComponentIn (O i)ᶜ q = {q} ∧
      a ∉ O i ∧ b ∉ O i ∧ a ∉ connectedComponentIn (O i)ᶜ q ∧ b ∉ connectedComponentIn (O i)ᶜ q) ∧
    (match r with
     | .plane => equilibria X = {q,a,b}
     | .closedLens => (equilibria X).Finite ∧ 3 ≤ (equilibria X).ncard ∧ (equilibria X).ncard ≤ D^2)

def Realization (D : ℕ) (r : Region) : Prop :=
  ∃ (A : Family) (bottom : ℝ → ℝ) (center : Plane), PeriodLens A bottom center ∧
    SpeedPositive A r bottom ∧
    ∃ (ε₀ : ℝ) (energy : Fin (Allocation.guarantee D r) → ℝ)
      (cycle : ℝ → Fin (Allocation.guarantee D r) → Set Plane),
    0 < ε₀ ∧ Function.Injective energy ∧
    (∀ i, energy i ∈ Ioo 0 (atPoint A.H center) ∧
      Tendsto (fun ε => Metric.hausdorffDist (cycle ε i) (energyOval A bottom (energy i)))
        (𝓝[>] 0) (𝓝 0)) ∧
    ∀ ε ∈ Ioo 0 ε₀, FieldDegree (A.field ε) = D ∧ NestAt r D (A.field ε) (cycle ε)

/-- The error-order formulation of the last assertion of Theorem 1.1. -/
def QuarticGrowth (r : Region) : Prop :=
  ∃ (K : ℝ) (D₀ : ℕ), 0 < K ∧ ∀ D ≥ D₀,
    |(Allocation.guarantee D r : ℝ) - Allocation.leadingCoefficient * (D : ℝ)^4| ≤ K*(D : ℝ)^3

/-- One error constant and one degree threshold for both positivity classes. -/
def UniformQuarticGrowth : Prop :=
  ∃ (K : ℝ) (D₀ : ℕ), 0 < K ∧ ∀ D ≥ D₀, ∀ r,
    |(Allocation.guarantee D r : ℝ) - Allocation.leadingCoefficient * (D : ℝ)^4| ≤ K*(D : ℝ)^3

theorem uniformQuarticGrowth_iff : UniformQuarticGrowth ↔ ∀ r, QuarticGrowth r := by
  constructor
  · rintro ⟨K,N,hK,bound⟩ r
    exact ⟨K,N,hK,fun D hD => bound D hD r⟩
  · intro h
    obtain ⟨K,N,hK,plane⟩ := h .plane
    obtain ⟨J,M,_,lens⟩ := h .closedLens
    refine ⟨max K J,max N M,hK.trans_le (le_max_left ..),?_⟩
    intro D hD r
    cases r with
    | plane =>
      exact (plane D ((le_max_left ..).trans hD)).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    | closedLens =>
      exact (lens D ((le_max_right ..).trans hD)).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

/-- The general Theorem 1.1 in the post-review standalone manuscript.
The rational perturbing field is chosen once inside each realization. -/
def MainStatement : Prop :=
  (∀ D ≥ 12, ∀ r, Realization D r) ∧ UniformQuarticGrowth

end Waterdrop
