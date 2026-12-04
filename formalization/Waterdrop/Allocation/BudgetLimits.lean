module

public import Waterdrop.Analysis.GradedEstimates
public import Waterdrop.Allocation.Coefficient
public import Waterdrop.Allocation.Integer

/-! Uniform estimates for the signed integer budgets in (5.1)–(5.5).
The index includes both positivity classes and does not require the row
to be admissible. This also permits use on proposed rounded rows. -/

@[expose] public noncomputable section
namespace Waterdrop.Allocation

structure BudgetPoint where
  D : ℕ
  m : ℕ
  region : Region
  positive : 1≤D
  room : 4*m≤D

namespace BudgetPoint
def scale : ApproximationScale BudgetPoint := ⟨fun x => x.D,fun x => by exact_mod_cast x.positive⟩
def z (x : BudgetPoint) : ℝ := (x.m:ℝ)/x.D
abbrev Fits := scale.Grade

theorem z_mem (x : BudgetPoint) : x.z∈Set.Icc (0:ℝ) (1/4) := by
  have pos := scale.positive x
  change 0<(x.D:ℝ) at pos
  refine ⟨div_nonneg (Nat.cast_nonneg _) pos.le,(div_le_iff₀ pos).mpr ?_⟩
  have room : 4*(x.m:ℝ)≤x.D := by exact_mod_cast x.room
  linarith

theorem degree_fit : Fits 1 (fun x => (x.D:ℤ)) (fun _ => 1) := by
  apply (scale.constant 1).congr _ (fun _ => rfl)
  intro x
  simp [scale,(show (x.D:ℝ)≠0 from (scale.positive x).ne')]

theorem spatial_fit : Fits 1 (fun x => (x.m:ℤ)) z := by
  apply (ApproximationScale.bounded_refl (s:=scale) (f:=z) (B:=1) zero_le_one
    (fun x => by rw [abs_of_nonneg (z_mem x).1]; linarith [(z_mem x).2])).congr _ (fun _ => rfl)
  intro x
  simp [z,scale]

theorem const_fit (k : ℤ) : Fits 0 (fun _ => k) (fun _ => (k:ℝ)) := scale.grade_constant k

theorem nu_fit : Fits 0 (fun x => x.region.nu) (fun x => (x.region.nu:ℝ)) := by
  simpa [ApproximationScale.Grade] using
    (ApproximationScale.bounded_refl (s:=scale) (f:=fun x => (x.region.nu:ℝ)) (B:=2) (by norm_num)
      (fun x => by cases x.region <;> norm_num [Region.nu]))

theorem numerator_fit : Fits 1 (fun x => numeratorBudget x.D x.region) (fun _ => 1) := by
  apply degree_fit.bounded_change (by decide) (M:=1) zero_le_one
  intro x
  cases x.region <;> simp [numeratorBudget]
  split_ifs <;> norm_num

theorem even_fit : Fits 1 (fun x => evenDegree x.D) (fun _ => 1) := by
  apply degree_fit.bounded_change (by decide) (M:=1) zero_le_one
  intro x
  have e : |evenDegree x.D-(x.D:ℤ)|≤1 := by rw [abs_le]; unfold evenDegree; omega
  exact_mod_cast e

theorem speed_fit : Fits 1 (fun x => evenDegree x.D-3*(x.m:ℤ)-2) (fun x => 1-3*x.z) := by
  exact ((even_fit.sub ((const_fit 3).mul spatial_fit)).sub (const_fit 2).raise).congr
    (fun _ => rfl) (fun _ => by norm_num)

def nodeBudget (x : BudgetPoint) : ℤ :=
  (x.m*(evenDegree x.D-3*(x.m:ℤ)-2)-(x.m:ℤ)^2/2-2)/2

theorem node_fit : Fits 2 nodeBudget (fun x => nodeLimit x.z) := by
  have square := (spatial_fit.mul spatial_fit).half (by decide)
  exact ((((spatial_fit.mul speed_fit).sub square).sub (const_fit 2).raise.raise).half (by decide)).congr
    (fun _ => by simp [nodeBudget,pow_two]) (fun _ => by dsimp [nodeLimit]; ring)

def powerBudget (j : ℕ) (x : BudgetPoint) : ℤ :=
  numeratorBudget x.D x.region-(j:ℤ)*((x.m:ℤ)+1)

theorem power_fit (j : ℕ) : Fits 1 (powerBudget j) (fun x => 1-(j:ℝ)*x.z) := by
  exact (numerator_fit.sub ((const_fit j).mul (spatial_fit.add (const_fit 1).raise))).congr
    (fun _ => rfl) (fun _ => by simp)

def capacityLimit (j : ℕ) (z : ℝ) :=
  z*(1-(j:ℝ)*z)+z^2/2-(max (((j:ℝ)+2)*z-1) 0)^2/2

theorem trace_fit (j : ℕ) :
    Fits 2 (fun x => traceBudget x.m x.region (powerBudget j x)) (fun x => capacityLimit j x.z) := by
  let d := (spatial_fit.add (const_fit 1).raise).sub nu_fit.raise
  let gap := ((((spatial_fit.add d).sub (power_fit j)).sub (const_fit 3).raise).max (const_fit 0).raise)
  have principal := spatial_fit.mul (power_fit j)
  have triangle := (spatial_fit.mul (spatial_fit.sub (const_fit 1).raise)).half (by decide)
  have extra := (((const_fit 2).sub nu_fit).mul (spatial_fit.sub (const_fit 1).raise)).raise
  have missing := (gap.mul (gap.add (const_fit 1).raise)).half (by decide)
  apply ((((principal.add triangle).add (const_fit 1).raise.raise).add extra).sub missing).congr
  · intro x
    rfl
  · intro x
    simp only [capacityLimit,add_zero,sub_zero]
    congr 2 <;> ring_nf

theorem width_fit : Fits 2 (fun x => traceBudget x.m x.region (numeratorBudget x.D x.region))
    (fun x => widthLimit x.z) := by
  apply (trace_fit 0).congr
  · intro x
    simp [powerBudget]
  · intro x
    have le : 2*x.z-1≤0 := by linarith [(z_mem x).2]
    simp [capacityLimit,widthLimit,max_eq_right le]

end BudgetPoint

theorem order_room {D m : ℕ} {r : Region} {q : Rule} (ok : admissible D m r q=true) :
    (q.order+2)*m+q.order≤D := by
  have dom := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have last : (m:ℤ)-1≤numeratorBudget D r-((q.order:ℤ)+1)*((m:ℤ)+1) := dom.2.2.2.1
  have p : numeratorBudget D r≤D := by
    cases r <;> simp [numeratorBudget]
    split_ifs <;> omega
  cases q <;> norm_num [Rule.order] at last ⊢ <;> omega

end Waterdrop.Allocation
