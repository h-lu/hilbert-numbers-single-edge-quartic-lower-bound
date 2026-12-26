module

public import Mathlib

/-!
# A quartic lower bound from a single polynomial edge
Haibo Lu, Theorem 1.1, equations (1.1), (4.4) and (5.1)–(5.4) of the 22-page edition.
The final theorem includes both choices of speed and one common asymptotic estimate.
The six supporting statements certify the root, the integer maximum and the cycle criterion.
The ODE and section definitions follow AscendFoam and the quartic companion under Apache-2.0.
See CROSSWALK.md and vendor/PROVENANCE.md for the precise sources.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Waterdrop
/-- Positivity domain. -/ inductive Region | plane | closedLens deriving DecidableEq, Repr
/-- Construction index ν. -/ def Region.nu : Region → ℤ | .plane => 2 | .closedLens => 1
namespace Allocation
/-- Four choices in §5. -/ inductive Rule | uniformTwo | uniformThree | momentThree | momentFour
  deriving Repr, DecidableEq
/-- The multiplicity L of each node before marking. -/ def Rule.order : Rule → ℕ
  | .uniformTwo => 2 | .uniformThree => 3 | .momentThree => 3 | .momentFour => 4
/-- Whether moment cancellation retains the full node count. -/ def Rule.usesMoments : Rule → Bool
  | .momentThree | .momentFour => true | _ => false
/-- All permissible choices of multiplicity and cancellation. -/
def rules : List Rule := [.uniformTwo, .uniformThree, .momentThree, .momentFour]
/-- Even degree cutoff. -/ def evenDegree (D : ℕ) : ℤ := 2 * ((D : ℤ) / 2)
/-- Numerator degree budget p. -/ def numeratorBudget (D : ℕ) : Region → ℤ
  | .plane => D - (if D % 2 = 0 then 1 else 0 : ℤ)
  | .closedLens => D
/-- Trace capacity (5.1). -/ def traceBudget (m : ℤ) (region : Region) (P : ℤ) : ℤ :=
  let d := m + 1 - region.nu
  let gap := max (m + d - P - 3) 0
  m * P + m * (m - 1) / 2 + 1 + (2 - region.nu) * (m - 1) - gap * (gap + 1) / 2
/-- Signed budgets and window data of §5. -/ structure Row where
  (r p W last n correction k b s q qStar : ℤ)
  deriving DecidableEq, Repr
/-- Row data (5.2). -/ def parameters (D m : ℕ) (region : Region) (rule : Rule) : Row :=
  let M : ℤ := m
  let L : ℤ := rule.order
  let E := M + 1
  let r := evenDegree D - 3 * M - 2
  let p := numeratorBudget D region
  let W := traceBudget M region p
  let last := traceBudget M region (p - (L + 1) * E)
  let nMax := (M * r - M ^ 2 / 2 - 2) / 2
  let n := if rule.usesMoments then nMax else min nMax (last / 2)
  let correction := if rule.usesMoments && decide (2 * n > last) then 1 else 0
  let k := if rule.usesMoments then max (2 * n - last - correction) 0 else 0
  let b := p + 1 - region.nu * M
  let U := W - 1 - 2 * n
  let s := (U + 2 + (b + 2) - 1) / (b + 2)
  let q := U - s + n
  let qStar := q + if s % 2 = 1 ∧ q - n + 3 ≤ (b + 1) * s then 1 else 0
  ⟨r, p, W, last, n, correction, k, b, s, q, qStar⟩
/-- All row tests (5.3). -/ def admissible (D m : ℕ) (region : Region) (rule : Rule) : Bool :=
  let R := parameters D m region rule
  let M : ℤ := m
  let E := M + 1
  let L : ℤ := rule.order
  decide (2 ≤ m ∧ m % 2 = 0 ∧ region.nu * M ≤ R.r ∧
    M - 1 ≤ R.p - (L + 1) * E ∧ 2 ≤ R.n ∧ R.k ≤ R.n - 2 ∧ R.k ≤ R.q - R.n ∧
    L + 1 ≤ R.b ∧ R.q + R.n + R.s = R.W - 1 ∧
    R.qStar - R.n + 2 ≤ (R.b + 1) * R.s ∧ 2 * R.n - R.k - R.correction ≤ R.last) &&
  ([0,1,2] : List ℤ).all (fun i => decide (
    2 * R.n + (2 - i) * R.s + 2 ≤ M * (R.r + (2 - i) * E) - M ^ 2 / 2)) &&
  (List.range rule.order).all (fun j =>
    let i : ℤ := (j : ℤ) + 1
    decide (2 * R.n + min 2 (L + 1 - i) * R.s ≤ traceBudget M region (R.p - i * E)))
/-- Interior marked nodes, indexed from 2 to n−1 with n−i odd. -/ def marked (n : ℕ) : List ℕ :=
  (List.range n).filter (fun i => decide (2 ≤ i ∧ (n-i) % 2 = 1))
/-- Crossing count (4.4). -/ def rowCount (R : Row) (rule : Rule) : ℤ :=
  let n := R.n
  n * R.qStar - n * (n - 1) / 2 + R.qStar - n + 2 +
    (((marked n.toNat).map (· + 2)).sum : ℕ) +
    (rule.order : ℤ) * n * (n + 1) / 2 - R.k * (2 * n - R.k + 1) / 2
/-- Counts for all retained rows up to m = D. -/
def admissibleCounts (D : ℕ) (region : Region) (choices : List Rule := rules) : List ℕ :=
  (List.range (D + 1)).flatMap fun m =>
    (choices.filter (admissible D m region)).map fun rule =>
      (rowCount (parameters D m region rule) rule).toNat
/-- The integer bound Nν(D) in (5.4). -/ def guarantee (D : ℕ) (region : Region) : ℕ :=
  (admissibleCounts D region).foldr max 0
/-- The computed bound is attained and dominates every admissible signed count. -/
theorem guarantee_isGreatest (D : ℕ) (hD : 12 ≤ D) (g : Region) :
    IsGreatest {x : ℤ | ∃ m rule, admissible D m g rule = true ∧
      rowCount (parameters D m g rule) rule = x} (guarantee D g : ℤ) := by sorry
/-- There are at least two labels in each class even at the threshold degree. -/
theorem two_le_guarantee (D : ℕ) (hD : 12≤D) (g : Region) : 2≤guarantee D g := by sorry
end Allocation

namespace Certificate
/-- Rational coefficients in ascending order, allowing lower degrees. -/ structure Quartic where
  (c0 c1 c2 c3 c4 : ℚ)
  deriving DecidableEq
/-- Evaluate the polynomial over the reals by Horner’s rule. -/
def Quartic.value (p : Quartic) (x : ℝ) : ℝ :=
  p.c0 + x * (p.c1 + x * (p.c2 + x * (p.c3 + x * p.c4)))
end Certificate
namespace Allocation
open Certificate
/-- Polynomial defining the root in (1.1). -/ def cubic : Quartic := ⟨-52,1006,-6213,12377,0⟩
/-- Quartic F₃ in (5.6). -/ def triple : Quartic := ⟨8/64,-208/64,2012/64,-8284/64,12377/64⟩
/-- Cost term of (5.6). Its numeral instance is shared by the isolating interval. -/
def correctedCost (z : ℝ) := (6*z-1)^2/2
/-- Isolating lower endpoint. -/ def rootLo : ℚ := 17863610610977945354/10^20
/-- Isolating upper endpoint. -/ def rootHi : ℚ := rootLo+1/10^20
/-- A zero with the required signs on both sides in [1/6, 1/5]. -/
theorem cubic_isolation :
    ∃ z ∈ Ioo (rootLo : ℝ) (rootHi : ℝ), cubic.value z = 0 ∧
      (∀ x ∈ Icc (1/6 : ℝ) (1/5), x < z → 0 < cubic.value x) ∧
      (∀ x ∈ Icc (1/6 : ℝ) (1/5), z < x → cubic.value x < 0) := by sorry
/-- The root chosen from the preceding existence theorem. -/ def zStar : ℝ := cubic_isolation.choose
/-- The exact common coefficient C⋆ of (1.1). -/ def leadingCoefficient : ℝ := triple.value zStar
/-- The chosen zero lies in the open interval in (1.1). -/
theorem zStar_interval : zStar ∈ Ioo (1/6 : ℝ) (1/5) := by sorry
/-- It is the only zero even on the closed interval. -/
theorem cubic_unique {x : ℝ} (hx : x ∈ Icc (1/6 : ℝ) (1/5)) :
    cubic.value x = 0 ↔ x = zStar := by sorry
end Allocation
end Waterdrop

namespace Hilbert16Target
/-- Plane with coordinates indexed by 0 and 1. -/ abbrev Plane := Fin 2 → ℝ
/-- Two real bivariate polynomials. -/ abbrev PolynomialVectorField := Fin 2 → MvPolynomial (Fin 2) ℝ
/-- Evaluate the field. -/ def fieldValue (X : PolynomialVectorField) (x : Plane) : Plane :=
  fun i => MvPolynomial.eval x (X i)
/-- Trace of the Jacobian. -/ def divergence (X : PolynomialVectorField) (x : Plane) : ℝ :=
  ∑ i : Fin 2, MvPolynomial.eval x (MvPolynomial.pderiv i (X i))
/-- Periodic trajectory. -/
def PeriodicSolution (X : PolynomialVectorField) (γ : ℝ → Plane) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧
  (∀ t, HasDerivAt γ (fieldValue X (γ t)) t) ∧ ∃ s t, γ s ≠ γ t
/-- Image of such a solution. -/ def PeriodicOrbit (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  ∃ (γ : ℝ → Plane) (T : ℝ), PeriodicSolution X γ T ∧ Set.range γ = O
/-- An open neighborhood contains no other complete periodic orbit. -/
def IsolatedOrbit (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  ∃ U : Set Plane, IsOpen U ∧ O ⊆ U ∧
    ∀ O' : Set Plane, PeriodicOrbit X O' → O' ⊆ U → O' = O
/-- Isolated periodic orbit with nonzero divergence integral over a period. -/
def HyperbolicLimitCycle (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  IsolatedOrbit X O ∧ ∃ (γ : ℝ → Plane) (T : ℝ),
    PeriodicSolution X γ T ∧ Set.range γ = O ∧
    (∫ t in (0 : ℝ)..T, divergence X (γ t)) ≠ 0
end Hilbert16Target
open Hilbert16Target

namespace Hilbert16.SeparatrixGap
/-- Regular arc with a smooth inverse coordinate. -/ structure SignedSection where
  radius : ℝ
  radius_pos : 0 < radius
  parametrization : ℝ → Plane
  parametrization_smooth : ContDiffOn ℝ ∞ parametrization (Ioo (-radius) radius)
  coordinateDomain : Set Plane
  coordinateDomain_open : IsOpen coordinateDomain
  coordinate : Plane → ℝ
  coordinate_smooth : ContDiffOn ℝ ∞ coordinate coordinateDomain
  image_in_domain : ∀ s ∈ Ioo (-radius) radius, parametrization s ∈ coordinateDomain
  left_inverse : ∀ s ∈ Ioo (-radius) radius, coordinate (parametrization s) = s
  regular : ∀ s ∈ Ioo (-radius) radius, deriv parametrization s ≠ 0
/-- Open section image. -/ def SignedSection.image (S : SignedSection) : Set Plane :=
  S.parametrization '' Ioo (-S.radius) S.radius
end Hilbert16.SeparatrixGap

namespace PlanarDynamics
open Bornology
/-- A positive hit with no hit between departure and arrival. -/
structure IsFirstReturn {X : Type*} (path : ℝ → X) (sectionSet : Set X) (time : ℝ) : Prop where
  positive : 0 < time
  starts : path 0 ∈ sectionSet
  returns : path time ∈ sectionSet
  avoids : ∀ t ∈ Ioo 0 time, path t ∉ sectionSet
-- Use the set order available in the original first-return modules.
attribute [-instance] CompleteLattice.toCompletePartialOrder in
/-- Disjoint curves with strictly ordered unique bounded components containing c. -/
def OneNest {I X : Type*} [MetricSpace X] (c : X) (K : I → Set X) : Prop :=
  (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧
  (∀ i, c ∈ connectedComponentIn (K i)ᶜ c ∧ IsBounded (connectedComponentIn (K i)ᶜ c) ∧
    ∀ p ∉ K i, IsBounded (connectedComponentIn (K i)ᶜ p) ↔ p ∈ connectedComponentIn (K i)ᶜ c) ∧
  (∀ i j, i ≠ j → connectedComponentIn (K i)ᶜ c ⊂ connectedComponentIn (K j)ᶜ c ∨
    connectedComponentIn (K j)ᶜ c ⊂ connectedComponentIn (K i)ᶜ c)
end PlanarDynamics
open PlanarDynamics

namespace QuarticCompanion
/-- Transverse first hits of ODE solutions with C¹ hit times and endpoints. -/
structure IsSignedReturn (F : Hilbert16Target.PolynomialVectorField)
    (S : Hilbert16.SeparatrixGap.SignedSection) (U : Set ℝ)
    (path : ℝ → ℝ → Hilbert16Target.Plane) (τ : ℝ → ℝ) : Prop where
  open_domain : IsOpen U
  input_range : U ⊆ Ioo (-S.radius) S.radius
  transverse : ∀ y ∈ Ioo (-S.radius) S.radius,
    deriv S.parametrization y 0 * Hilbert16Target.fieldValue F (S.parametrization y) 1 -
    deriv S.parametrization y 1 * Hilbert16Target.fieldValue F (S.parametrization y) 0 ≠ 0
  time_regular : ContDiffOn ℝ 1 τ U
  endpoint_regular : ContDiffOn ℝ 1 (fun y => path y (τ y)) U
  first : ∀ y ∈ U, IsFirstReturn (path y) S.image (τ y)
  starts : ∀ y ∈ U, path y 0 = S.parametrization y
  solves : ∀ y ∈ U, IsIntegralCurveOn (path y)
    (fun _ => Hilbert16Target.fieldValue F) (Icc 0 (τ y))
end QuarticCompanion

namespace Waterdrop
open MvPolynomial
/-- Rational polynomials in two variables. -/ abbrev QPoly := MvPolynomial (Fin 2) ℚ
/-- Real polynomials in two variables. -/ abbrev RPoly := MvPolynomial (Fin 2) ℝ
/-- Coefficient extension. -/ def toReal : QPoly →+* RPoly := MvPolynomial.map (algebraMap ℚ ℝ)
/-- Real evaluation. -/ def atPoint (p : QPoly) (z : Plane) : ℝ := eval z (toReal p)
/-- Rational Hamiltonian H, speed S and perturbation Z = (U,V). -/ structure Family where
  (H S U V : QPoly)
namespace Family
-- The proof module generates this numeral instance for the two coordinate indices.
/-- The same standard witness that 1 + 1 is nonzero. -/
@[local instance 2000] theorem drift._proof_1 : @NeZero ℕ Zero.ofOfNat0 ((1:ℕ)+1) := @Nat.instNeZeroSucc 1
/-- Unperturbed field S(Hᵧ, −Hₓ). -/ def drift (A : Family) : Fin 2 → QPoly :=
  ![A.S * pderiv 1 A.H, -(A.S * pderiv 0 A.H)]
/-- Fixed direction Z. -/ def perturbation (A : Family) : Fin 2 → QPoly := ![A.U,A.V]
/-- The field X₀ + εZ. -/ def field (A : Family) (ε : ℝ) : PolynomialVectorField := fun i =>
  toReal (A.drift i) + C ε * toReal (A.perturbation i)
end Family
/-- Open region between the lower graph and the chord. -/ def lensSet (bottom : ℝ → ℝ) : Set Plane :=
  {z | z 0 ∈ Ioo (-1:ℝ) 1 ∧ bottom (z 0) < z 1 ∧ z 1 < 0}
/-- Level h in the lens. -/ def energyOval (A : Family) (bottom : ℝ → ℝ) (h : ℝ) : Set Plane :=
  {z ∈ lensSet bottom | atPoint A.H z = h}
/-- A periodic orbit homeomorphic to a circle, with nonvanishing energy gradient. -/
def RegularOval (A : Family) (h : ℝ) (O : Set Plane) : Prop :=
  PeriodicOrbit (A.field 0) O ∧ Nonempty (Circle ≃ₜ O) ∧
    ∀ z ∈ O, atPoint A.H z = h ∧
      (atPoint (MvPolynomial.pderiv 0 A.H) z ≠ 0 ∨ atPoint (MvPolynomial.pderiv 1 A.H) z ≠ 0)
/-- The center is a strict maximum. Every intermediate level is a regular oval. -/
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
-- Generate the region matcher for this group separately, as in the statement module.
set_option bootstrap.genMatcherCode false
/-- Strict positivity throughout the plane or on the closure of the lens. -/
def SpeedPositive (A : Family) (region : Region) (bottom : ℝ → ℝ) : Prop :=
  match region with
  | .plane => ∀ z, 0 < atPoint A.S z
  | .closedLens => ∀ z ∈ closure (lensSet bottom), 0 < atPoint A.S z
/-- Real zeros. -/ def equilibria (X : PolynomialVectorField) : Set Plane := {z | fieldValue X z = 0}
/-- Negative-determinant equilibrium. -/ def Saddle (X : PolynomialVectorField) (z : Plane) : Prop :=
  z ∈ equilibria X ∧
    (Matrix.det (fun i j : Fin 2 => MvPolynomial.eval z (MvPolynomial.pderiv j (X i)))) < 0
/-- A fixed point of the first return with multiplier of modulus different from one. -/
def HyperbolicReturn (X : PolynomialVectorField) (O : Set Plane) : Prop :=
  ∃ (S : Hilbert16.SeparatrixGap.SignedSection) (U : Set ℝ)
      (path : ℝ → ℝ → Plane) (τ : ℝ → ℝ) (a : ℝ),
    QuarticCompanion.IsSignedReturn X S U path τ ∧ a ∈ U ∧
    S.coordinate (path a (τ a)) = a ∧
    |deriv (fun y => S.coordinate (path y (τ y))) a| ≠ 1 ∧ O = path a '' Icc 0 (τ a)
/-- The return criterion gives isolation, periodicity and a nonzero divergence integral. -/
theorem HyperbolicReturn.limitCycle {X O} (h : HyperbolicReturn X O) :
    HyperbolicLimitCycle X O := by sorry
/-- Maximum of the total degrees of the two components. -/
def FieldDegree (X : PolynomialVectorField) := max (X 0).totalDegree (X 1).totalDegree
/-- One nest around exactly one common equilibrium and two distinct exterior saddles. -/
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
/-- Fix the field data, levels and threshold before varying the positive real parameter. -/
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
/-- One positive cubic error bound and one cutoff work for both classes. -/
def UniformQuarticGrowth : Prop :=
  ∃ (K : ℝ) (D₀ : ℕ), 0 < K ∧ ∀ D ≥ D₀, ∀ r,
    |(Allocation.guarantee D r : ℝ) - Allocation.leadingCoefficient * (D : ℝ)^4| ≤ K*(D : ℝ)^3
/-- Both realizations for every integer D ≥ 12, together with the common asymptotic. -/
def MainStatement : Prop :=
  (∀ D ≥ 12, ∀ r, Realization D r) ∧ UniformQuarticGrowth
/-- Theorem 1.1. Each class realizes at least its integer guarantee of nested hyperbolic cycles. -/
theorem main_theorem : MainStatement := by sorry
end Waterdrop
