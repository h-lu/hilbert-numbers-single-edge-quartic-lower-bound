module

public import Waterdrop.Allocation.MomentFeasibility
public import Waterdrop.Statement

@[expose] public section

/-! The rounded lower estimate and the uniform cubic remainder of the
integer maximum in Theorem 1.1, with the exact optimizing coefficient. -/

noncomputable section
namespace Waterdrop.Allocation
open Set Filter BudgetPoint Rounded
open scoped Topology

theorem maximum_lower : ∃ C≥0, ∀ r : Region, ∀ᶠ D : ℕ in atTop,
    leadingCoefficient*(D:ℝ)^4-C*(D:ℝ)^3≤guarantee D r := by
  obtain ⟨K,kp,count⟩ := count_error .momentThree
  obtain ⟨L,lp,lip⟩ := quartic_lipschitz triple
  refine ⟨K+2*L,by positivity,?_⟩
  intro r
  have large := (ratio_limit r).eventually (lt_mem_nhds zStar_interval.1)
  have atD : ∀ᶠ t : ℕ in atTop, 12≤degree t := (tendsto_add_atTop_nat 1).eventually (eventually_ge_atTop 12)
  have bound : ∀ᶠ t : ℕ in atTop, leadingCoefficient*(degree t:ℝ)^4-(K+2*L)*(degree t:ℝ)^3≤
      guarantee (degree t) r := by
    filter_upwards [eventually_admissible r,large,atD] with t ok right hd
    let x := point r t
    let d : ℝ := degree t
    have dp : 0<d := by dsimp [d,degree]; positivity
    have marked : 2≤(row .momentThree x).n :=
      (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2.2.2.2.1
    have rc := (abs_le.mp (count x marked)).1
    rw [moment_three_right right.le] at rc
    have lips := lip x.z ⟨(z_mem x).1,by linarith [(z_mem x).2]⟩ zStar
      ⟨by linarith [zStar_interval.1],by linarith [zStar_interval.2]⟩
    have near := (abs_le.mp (lips.trans (mul_le_mul_of_nonneg_left (ratio_error r t) lp))).1
    change -(L*(2/d))≤triple.value x.z-leadingCoefficient at near
    have maximum := (guarantee_isGreatest (degree t) hd r).2
      (show rowCount (row .momentThree x) .momentThree∈_ from ⟨order t,.momentThree,ok,rfl⟩)
    have compare : (rowCount (row .momentThree x) .momentThree:ℝ)≤guarantee (degree t) r := by exact_mod_cast maximum
    change -(K/d)≤(rowCount (row .momentThree x) .momentThree:ℝ)/d^4-triple.value x.z at rc
    have e : leadingCoefficient-(K+2*L)/d≤(rowCount (row .momentThree x) .momentThree:ℝ)/d^4 := by
      rw [add_div,show 2*L/d=L*(2/d) by ring]
      linarith only [near,rc]
    have E := (le_div_iff₀ (pow_pos dp 4)).mp e
    change leadingCoefficient*d^4-(K+2*L)*d^3≤_
    apply le_trans _ compare
    convert E using 1
    field_simp
  obtain ⟨N,hN⟩ := eventually_atTop.mp bound
  apply eventually_atTop.mpr
  refine ⟨N+1,fun D hD => ?_⟩
  simpa only [degree,show D-1+1=D by omega] using hN (D-1) (by omega)

end Waterdrop.Allocation

namespace Waterdrop
open Filter

theorem uniform_quartic_growth : UniformQuarticGrowth := by
  obtain ⟨A,ap,upper⟩ := Allocation.maximum_upper
  obtain ⟨B,bp,lower⟩ := Allocation.maximum_lower
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp (lower .plane)
  obtain ⟨N₂,h₂⟩ := eventually_atTop.mp (lower .closedLens)
  let N := max N₁ N₂
  have all (D) (h : N≤D) (r : Region) : Allocation.leadingCoefficient*(D:ℝ)^4-B*(D:ℝ)^3≤Allocation.guarantee D r := by
    cases r
    · exact h₁ D ((le_max_left ..).trans h)
    · exact h₂ D ((le_max_right ..).trans h)
  refine ⟨A+B+1,max 12 N,by linarith,?_⟩
  intro D hd r
  have u := upper D ((le_max_left ..).trans hd) r
  have l := all D ((le_max_right ..).trans hd) r
  have d : 0≤(D:ℝ)^3 := by positivity
  rw [abs_le]
  constructor <;> nlinarith only [u,l,mul_nonneg ap d,mul_nonneg bp d,d]

end Waterdrop
