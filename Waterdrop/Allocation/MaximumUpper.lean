module

public import Waterdrop.Allocation.RowLimits
public import Waterdrop.Allocation.Comparison
public import Waterdrop.Allocation.Feasible

/-! Comparison of all four discrete allocation classes with the same
coefficient. The uniform cubic error survives the maximum at every degree. -/

@[expose] public noncomputable section
namespace Waterdrop.Allocation
open Set BudgetPoint

private theorem cap_four (z : ℝ) : capacityLimit 4 z=2*nodeLimit z-(max (6*z-1) 0)^2/2 := by
  norm_num [capacityLimit,nodeLimit]
  ring

private theorem cap_five (z : ℝ) : capacityLimit 5 z=2*nodeLimit z-z^2-(max (7*z-1) 0)^2/2 := by
  norm_num [capacityLimit,nodeLimit]
  ring

theorem three_profiles (z : ℝ) :
    nodes .uniformThree z=nodeLimit z-(max (6*z-1) 0)^2/4 ∧
    cost .momentThree z=(max (6*z-1) 0)^2/2 := by
  simp only [nodes,cost,Rule.order,Rule.usesMoments,Bool.false_eq_true,ite_false,ite_true,
    show 3+1=4 by rfl,cap_four]
  constructor
  · rw [min_eq_right (by nlinarith [sq_nonneg (max (6*z-1) 0)])]
    ring
  · rw [max_eq_left (by nlinarith [sq_nonneg (max (6*z-1) 0)])]
    ring

theorem four_profile (z : ℝ) : cost .momentFour z=z^2+(max (7*z-1) 0)^2/2 := by
  simp only [cost,nodes,Rule.usesMoments,Rule.order,ite_true,show 4+1=5 by rfl,cap_five]
  rw [max_eq_left (by nlinarith [sq_nonneg z,sq_nonneg (max (7*z-1) 0)])]
  ring

theorem moment_three_right {z : ℝ} (hz : 1/6≤z) : objective .momentThree z=triple.value z := by
  rw [objective,(three_profiles z).2,triple_identity,max_eq_left (by linarith : 0≤6*z-1)]
  simp only [nodes,Rule.usesMoments,ite_true,Rule.order,correctedCost]
  push_cast
  ring

theorem objective_le {q : Rule} {z : ℝ} (hz : z∈Icc 0 (1/((q.order:ℝ)+2))) :
    objective q z≤leadingCoefficient := by
  obtain ⟨_,left,b₂,b₃,b₄⟩ := comparison_below_witness
  have below := rational_witness.2.2.2
  have ltL {x : ℝ} (h : x≤leftTriple.value (1/6)) : x≤leadingCoefficient := h.trans (left.trans below).le
  have lt₃ {x : ℝ} (h : x∈Icc 0 (1/6:ℝ)) : leftTriple.value x≤leadingCoefficient :=
    ltL (leftTriple_increasing.monotoneOn h ⟨by norm_num,le_rfl⟩ h.2)
  cases q with
  | uniformTwo =>
    let v := nodes .uniformTwo z
    have vn : v≤nodeLimit z := min_le_left ..
    have B : 0≤widthLimit z-nodeLimit z/2 := by
      dsimp [widthLimit,nodeLimit]
      nlinarith [hz.1,sq_nonneg z]
    have cap : objective .uniformTwo z≤uniformTwo.value z := by
      rw [(comparison_identities z).1]
      change v*(widthLimit z+((2:ℝ)/2-5/4)*v)-0*v+0^2/2≤_
      nlinarith only [mul_nonneg (sub_nonneg.mpr vn) (show 0≤widthLimit z-(nodeLimit z+v)/4 by linarith)]
    exact cap.trans ((appendixF_bounds.1 z ⟨hz.1,by norm_num [Rule.order] at hz; linarith [hz.2]⟩).trans
      (b₂.trans below)).le
  | uniformThree =>
    rw [objective,(three_profiles z).1]
    by_cases low : z≤1/6
    · rw [max_eq_right (by linarith : 6*z-1≤0)]
      have eq := leftTriple_identity z
      convert lt₃ ⟨hz.1,low⟩ using 1
      rw [eq]
      norm_num [Rule.order,cost,Rule.usesMoments]
      ring
      simp
    · have interval : z∈Icc (1/6:ℝ) (1/5) := ⟨le_of_not_ge low,by convert hz.2 using 1; norm_num [Rule.order]⟩
      rw [max_eq_left (by linarith : 0≤6*z-1)]
      apply le_trans _ ((appendixF_bounds.2.1 z interval).trans (b₃.trans below)).le
      apply le_of_eq
      rw [(comparison_identities z).2.1]
      norm_num [Rule.order,cost,Rule.usesMoments,nodeLimit,widthLimit]
      ring
  | momentThree =>
    by_cases low : z≤1/6
    · rw [objective,(three_profiles z).2,max_eq_right (by linarith : 6*z-1≤0)]
      convert lt₃ ⟨hz.1,low⟩ using 1
      rw [leftTriple_identity]
      norm_num [Rule.order,nodes,Rule.usesMoments]
      ring
      simp
    · rw [moment_three_right (le_of_not_ge low)]
      by_cases eq : z=zStar
      · exact eq ▸ le_rfl
      · exact (triple_strict_max ⟨le_of_not_ge low,by convert hz.2 using 1; norm_num [Rule.order]⟩ eq).le
  | momentFour =>
    rw [objective,four_profile]
    by_cases low : z≤1/7
    · rw [max_eq_right (by linarith : 7*z-1≤0)]
      apply le_trans _ ((appendixF_bounds.2.2.1 z ⟨hz.1,low⟩).trans (b₄.trans below)).le
      apply le_of_eq
      rw [(comparison_identities z).2.2.1]
      norm_num [Rule.order,nodes,Rule.usesMoments]
      ring
      simp
    · rw [max_eq_left (by linarith : 0≤7*z-1)]
      apply le_trans _ ((appendixF_bounds.2.2.2 z ⟨le_of_not_ge low,by convert hz.2 using 1; norm_num [Rule.order]⟩).trans
        (b₄.trans below)).le
      apply le_of_eq
      rw [(comparison_identities z).2.2.2]
      norm_num [Rule.order,nodes,Rule.usesMoments]
      ring
      simp

theorem maximum_upper : ∃ C≥0, ∀ D≥12, ∀ r : Region,
    (guarantee D r:ℝ)≤leadingCoefficient*(D:ℝ)^4+C*(D:ℝ)^3 := by
  choose K nonneg errors using BudgetPoint.count_error
  let C := K .uniformTwo+K .uniformThree+K .momentThree+K .momentFour
  have b₀ := nonneg Rule.uniformTwo
  have b₁ := nonneg Rule.uniformThree
  have b₂ := nonneg Rule.momentThree
  have b₃ := nonneg Rule.momentFour
  have bounded (q : Rule) : K q≤C := by
    cases q <;> dsimp only [C] <;> linarith
  refine ⟨C,(nonneg _).trans (bounded .uniformTwo),?_⟩
  intro D hD r
  obtain ⟨m,q,ok,val⟩ := (guarantee_isGreatest D hD r).1
  have room := order_room ok
  have mr : 4*m≤D := by cases q <;> norm_num [Rule.order] at room <;> omega
  let x : BudgetPoint := ⟨D,m,r,by omega,mr⟩
  have dp : 0<(D:ℝ) := by exact_mod_cast (by omega : 0<D)
  have bound : x.z≤1/((q.order:ℝ)+2) := by
    change (m:ℝ)/D≤_
    rw [div_le_div_iff₀ dp (by positivity)]
    have d : (q.order+2)*m≤D := by omega
    have h : ((q.order:ℝ)+2)*(m:ℝ)≤D := by exact_mod_cast d
    linarith
  have top := objective_le (q:=q) ⟨(z_mem x).1,bound⟩
  have hn : 2≤(row q x).n := (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2.2.2.2.1
  have err := (abs_le.mp (errors q x hn)).2
  change (rowCount (parameters D m r q) q:ℝ)/(D:ℝ)^4-objective q x.z≤K q/(D:ℝ) at err
  rw [val] at err
  have h := (div_le_iff₀ (pow_pos dp 4)).mp (show (guarantee D r:ℝ)/(D:ℝ)^4≤leadingCoefficient+C/(D:ℝ) by
    push_cast at err
    linarith only [err,top,div_le_div_of_nonneg_right (bounded q) dp.le])
  convert h using 1
  field_simp

end Waterdrop.Allocation
