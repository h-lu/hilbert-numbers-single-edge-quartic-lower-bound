module

public import Waterdrop.Allocation.Integer
public import Mathlib.Tactic

/-! Spatial capacities for all numerator blocks of an admissible row. -/

@[expose] public section
namespace Waterdrop.Allocation

def spatialBudget (D m : ℕ) (r : Region) (i : ℕ) : ℕ :=
  (numeratorBudget D r - (i:ℤ)*((m:ℤ)+1)).toNat

theorem spatialBudget_spec {D m : ℕ} {r : Region} {rule : Rule}
    (ok : admissible D m r rule=true) {i : ℕ} (hi : i≤rule.order+1) :
    m≤spatialBudget D m r i+1 ∧
    (spatialBudget D m r i:ℤ)=(parameters D m r rule).p-(i:ℤ)*((m:ℤ)+1) := by
  have dom := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have hm : 2≤m := dom.1
  have last : (m:ℤ)-1 ≤ numeratorBudget D r-((rule.order:ℤ)+1)*((m:ℤ)+1) := dom.2.2.2.1
  have low := mul_le_mul_of_nonneg_right (show (i:ℤ)≤(rule.order:ℤ)+1 by exact_mod_cast hi)
    (show (0:ℤ)≤m+1 by positivity)
  change m≤(numeratorBudget D r - (i:ℤ)*((m:ℤ)+1)).toNat+1 ∧ _
  change _ ∧ ((numeratorBudget D r - (i:ℤ)*((m:ℤ)+1)).toNat:ℤ)=_
  change _ ∧ _=numeratorBudget D r-(i:ℤ)*((m:ℤ)+1)
  omega

/-- The first speed test leaves room in the constant numerator block. -/
theorem constant_speed_room {D m : ℕ} {r : Region} {rule : Rule}
    (ok : admissible D m r rule=true) :
    let A := parameters D m r rule
    2*A.n+2*A.s < A.W := by
  intro A
  have tests := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp ok).1)
  have dom := of_decide_eq_true tests.1
  have hm : 2≤m := dom.1
  have regionBound : r.nu*(m:ℤ)≤A.r := dom.2.2.1
  have speed := of_decide_eq_true (List.all_eq_true.mp tests.2 0 (by simp))
  change 2*A.n+(2-0)*A.s+2≤(m:ℤ)*(A.r+(2-0)*((m:ℤ)+1))-(m:ℤ)^2/2 at speed
  have gap : A.r+3*(m:ℤ)+1≤A.p := by
    change evenDegree D-3*(m:ℤ)-2+3*(m:ℤ)+1≤numeratorBudget D r
    cases r <;> simp only [evenDegree,numeratorBudget] <;> (try split) <;> omega
  have regionLo : (m:ℤ)≤A.r := by cases r <;> simp only [Region.nu] at regionBound <;> omega
  have fits := mul_le_mul_of_nonneg_left (by omega : A.r+2*((m:ℤ)+1)≤A.p) (Int.natCast_nonneg m)
  have zeroGap : max ((m:ℤ)+((m:ℤ)+1-r.nu)-A.p-3) 0=0 := by
    cases r <;> simp only [Region.nu] <;> omega
  have extra : 0≤(2-r.nu)*((m:ℤ)-1) := mul_nonneg (by cases r <;> decide) (by omega)
  have tri := mul_nonneg (Int.natCast_nonneg m) (show (0:ℤ)≤m-1 by omega)
  change _ < traceBudget m r A.p
  simp only [traceBudget,zeroGap,zero_mul,Int.zero_ediv,sub_zero]
  simp only [sub_zero] at speed
  have sq := sq_nonneg (m:ℤ)
  omega

theorem middle_room {D m : ℕ} {r : Region} {rule : Rule}
    (ok : admissible D m r rule=true) {i : ℕ} (pos : 0 < i) (hi : i≤rule.order) :
    let A := parameters D m r rule
    2*A.n+(min 2 (rule.order+1-i):ℕ)*A.s ≤ traceBudget m r (spatialBudget D m r i) := by
  intro A
  have raw := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (i-1)
    (List.mem_range.mpr (by omega)))
  have pred : ((i-1:ℕ):ℤ)+1=i := by omega
  have slot : (min 2 (rule.order+1-i):ℕ)=(min (2:ℤ) ((rule.order:ℤ)+1-i)) := by omega
  rw [(spatialBudget_spec ok (by omega : i≤rule.order+1)).2,slot]
  simpa only [pred] using raw

end Waterdrop.Allocation
