module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Tactic

/-! Equations (4.3) and (5.1)–(5.4). Intermediate spatial degrees are signed
integers: an infeasible negative budget cannot become zero by truncation. -/

@[expose] public section
namespace Waterdrop

inductive Region | plane | closedLens deriving DecidableEq, Repr

def Region.nu : Region → ℤ | .plane => 2 | .closedLens => 1

namespace Allocation

inductive Rule | uniformTwo | uniformThree | momentThree | momentFour
  deriving Repr, DecidableEq

def Rule.order : Rule → ℕ
  | .uniformTwo => 2 | .uniformThree => 3 | .momentThree => 3 | .momentFour => 4

def Rule.usesMoments : Rule → Bool
  | .momentThree | .momentFour => true | _ => false

def rules : List Rule := [.uniformTwo, .uniformThree, .momentThree, .momentFour]

def evenDegree (D : ℕ) : ℤ := 2 * ((D : ℤ) / 2)

def numeratorBudget (D : ℕ) : Region → ℤ
  | .plane => D - (if D % 2 = 0 then 1 else 0 : ℤ)
  | .closedLens => D

/-- Cardinality in (5.1) on its stated domain P ≥ m-1. -/
def traceBudget (m : ℤ) (region : Region) (P : ℤ) : ℤ :=
  let d := m + 1 - region.nu
  let gap := max (m + d - P - 3) 0
  m * P + m * (m - 1) / 2 + 1 + (2 - region.nu) * (m - 1) - gap * (gap + 1) / 2

structure Row where
  r : ℤ
  p : ℤ
  W : ℤ
  last : ℤ
  n : ℤ
  correction : ℤ
  k : ℤ
  b : ℤ
  s : ℤ
  q : ℤ
  qStar : ℤ
  deriving DecidableEq, Repr

def parameters (D m : ℕ) (region : Region) (rule : Rule) : Row :=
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

/-- All domain conditions and all three families of tests in the paper. -/
def admissible (D m : ℕ) (region : Region) (rule : Rule) : Bool :=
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

/-- The marked sum is computed on the indices themselves. -/
def marked (n : ℕ) : List ℕ :=
  (List.range n).filter (fun i => decide (2 ≤ i ∧ (n-i) % 2 = 1))

def rowCount (R : Row) (rule : Rule) : ℤ :=
  let n := R.n
  n * R.qStar - n * (n - 1) / 2 + R.qStar - n + 2 +
    (((marked n.toNat).map (· + 2)).sum : ℕ) +
    (rule.order : ℤ) * n * (n + 1) / 2 - R.k * (2 * n - R.k + 1) / 2

def admissibleCounts (D : ℕ) (region : Region) (choices : List Rule := rules) : List ℕ :=
  (List.range (D + 1)).flatMap fun m =>
    (choices.filter (admissible D m region)).map fun rule =>
      (rowCount (parameters D m region rule) rule).toNat

def guarantee (D : ℕ) (region : Region) : ℕ :=
  (admissibleCounts D region).foldr max 0

theorem admissible_m_le {D m : ℕ} {region : Region} {rule : Rule}
    (h : admissible D m region rule = true) : m ≤ D := by
  have h₀ := ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1)
  simp only [decide_eq_true_eq] at h₀
  have hr := h₀.2.2.1
  change region.nu * (m : ℤ) ≤ evenDegree D - 3 * (m : ℤ) - 2 at hr
  cases region <;> simp [Region.nu, evenDegree] at hr <;> omega

theorem mem_admissibleCounts_iff {D : ℕ} {region : Region} {c : ℕ} :
    c ∈ admissibleCounts D region ↔
      ∃ m rule, admissible D m region rule = true ∧
        (rowCount (parameters D m region rule) rule).toNat = c := by
  simp only [admissibleCounts, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨m, _, rule, ⟨_, hr⟩, hc⟩
    exact ⟨m, rule, hr, hc⟩
  · rintro ⟨m, rule, hr, hc⟩
    refine ⟨m, Nat.lt_succ_of_le (admissible_m_le hr), rule, ⟨?_,hr⟩, hc⟩
    cases rule <;> decide

private theorem foldr_max_bounds (xs : List ℕ) (a : ℕ) :
    xs.foldr max 0 ≤ a ↔ ∀ c ∈ xs, c ≤ a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [max_le_iff, ih]

/-- Upper bounds for the computed maximum are exactly bounds for every
admissible row. In particular the search has no implicit cutoff on m. -/
theorem guarantee_le_iff (D : ℕ) (region : Region) (a : ℕ) :
    guarantee D region ≤ a ↔ ∀ m rule, admissible D m region rule = true →
      (rowCount (parameters D m region rule) rule).toNat ≤ a := by
  rw [guarantee, foldr_max_bounds]
  constructor
  · intro h m rule hr
    exact h _ (mem_admissibleCounts_iff.mpr ⟨m,rule,hr,rfl⟩)
  · intro h c hc
    obtain ⟨m,rule,hr,rfl⟩ := mem_admissibleCounts_iff.mp hc
    exact h m rule hr

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
theorem finite_guarantees :
    guarantee 12 .plane = 62 ∧ guarantee 12 .closedLens = 71 ∧
    guarantee 28 .plane = 2611 ∧ guarantee 28 .closedLens = 2946 := by
  decide +kernel

theorem degree28_table :
    parameters 28 4 .plane .momentThree = ⟨14,27,115,35,23,1,10,20,4,87,87⟩ ∧
    parameters 28 4 .closedLens .momentThree = ⟨14,28,122,42,23,1,3,25,3,95,96⟩ := by
  decide +kernel

set_option maxRecDepth 18000 in
theorem degree28_uniform_maxima :
    (admissibleCounts 28 .plane [.uniformTwo,.uniformThree]).foldr max 0 = 2520 ∧
    (admissibleCounts 28 .closedLens [.uniformTwo,.uniformThree]).foldr max 0 = 2736 := by
  decide +kernel

theorem degree28_moment_attainment :
    admissible 28 4 .plane .momentThree = true ∧
    admissible 28 4 .closedLens .momentThree = true ∧
    rowCount (parameters 28 4 .plane .momentThree) .momentThree = 2611 ∧
    rowCount (parameters 28 4 .closedLens .momentThree) .momentThree = 2946 := by
  decide +kernel

end Allocation
end Waterdrop
