module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! Simplicity, the number of distinct roots, and exhaustion by a finite set. -/

@[expose] public noncomputable section
namespace Waterdrop.SimpleRoots
open Polynomial
open scoped Polynomial
variable {K : Type*} [Field K]

theorem nodup_of_simple (p : K[X]) (hp : p ≠ 0)
    (h : ∀ z, p.IsRoot z → p.derivative.eval z ≠ 0) : p.roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  apply le_of_not_gt
  intro many
  obtain ⟨hz,hd⟩ := (one_lt_rootMultiplicity_iff_isRoot hp).mp many
  exact h z hz hd

/-- Over an algebraically closed field a nonzero polynomial with only simple
roots has as many distinct roots as its degree. -/
theorem card_of_simple [IsAlgClosed K] [DecidableEq K] (p : K[X]) (hp : p ≠ 0)
    (h : ∀ z, p.IsRoot z → p.derivative.eval z ≠ 0) :
    p.roots.toFinset.card = p.natDegree := by
  have nd := nodup_of_simple p hp h
  rw [Multiset.toFinset_card_of_nodup nd,IsAlgClosed.card_roots_eq_natDegree]

/-- A finite list of distinct roots that attains the degree exhausts the
roots of a nonzero polynomial. -/
theorem exhaust [DecidableEq K] {p : K[X]} (hp : p ≠ 0) (S : Finset K) (roots : ∀ z ∈ S, p.IsRoot z)
    (enough : p.natDegree ≤ S.card) : ∀ z, p.IsRoot z ↔ z ∈ S := by
  have sub : S ⊆ p.roots.toFinset := fun z hz => Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (roots z hz))
  have eq := Finset.eq_of_subset_of_card_le sub ((Multiset.toFinset_card_le _).trans (p.card_roots'.trans enough))
  intro z
  rw [eq,Multiset.mem_toFinset,mem_roots hp]

end Waterdrop.SimpleRoots
