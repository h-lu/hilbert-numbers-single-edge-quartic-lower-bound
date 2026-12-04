module

public import Waterdrop.Allocation.RoundedScale
public import Waterdrop.Allocation.MaximumUpper

/-! Exact integer tests and eventual feasibility of the rounded
moment-three rows, for both speed-positivity regions. -/

@[expose] public noncomputable section
namespace Waterdrop.Allocation
open Set Filter BudgetPoint
open scoped Topology

theorem moment_three_admissible (x : BudgetPoint)
    (order : 2≤x.m ∧ x.m%2=0) (speed : x.region.nu*(x.m:ℤ)≤(row .momentThree x).r)
    (last : (x.m:ℤ)-1≤powerBudget 4 x) (nodes : 2≤(row .momentThree x).n)
    (marks : (row .momentThree x).k≤(row .momentThree x).n-2)
    (cost : (row .momentThree x).k≤(row .momentThree x).q-(row .momentThree x).n)
    (chord : 4≤(row .momentThree x).b)
    (tail : (row .momentThree x).s≤(x.m:ℤ)*(x.m+1))
    (middle : ∀ i : Fin 3, 2*(row .momentThree x).n+
      min 2 (3-(i:ℤ))*(row .momentThree x).s≤traceBudget x.m x.region (powerBudget (i.val+1) x)) :
    admissible x.D x.m x.region .momentThree=true := by
  let R := row .momentThree x
  let M : ℤ := x.m
  have basic : 2*R.n+2≤M*R.r-M^2/2 := by
    change 2*((M*R.r-M^2/2-2)/2)+2≤_
    omega
  have budget : R.q+R.n+R.s=R.W-1 := by change R.W-1-2*R.n-R.s+R.n+R.n+R.s=R.W-1; ring
  have denom : 0<R.b+2 := by change 4≤R.b at chord; omega
  have ceil := Int.ediv_mul_add_emod (R.W-1-2*R.n+2+(R.b+2)-1) (R.b+2)
  have rem := Int.emod_lt_of_pos (R.W-1-2*R.n+2+(R.b+2)-1) denom
  change R.s*(R.b+2)+_= _ at ceil
  have tailbound : R.qStar-R.n+2≤(R.b+1)*R.s := by
    change R.q+(if R.s%2=1 ∧ R.q-R.n+3≤(R.b+1)*R.s then 1 else 0)-R.n+2≤_
    split_ifs with h
    · linarith only [h.2]
    · linarith only [ceil,rem,budget]
  have endcap : 2*R.n-R.k-R.correction≤R.last := by
    change 2*R.n-max (2*R.n-R.last-R.correction) 0-R.correction≤R.last
    linarith only [le_max_left (2*R.n-R.last-R.correction) (0:ℤ)]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨order.1,order.2,speed,last,nodes,marks,cost,chord,budget,tailbound,endcap⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    apply decide_eq_true
    rcases hi with rfl|rfl|rfl <;> change 2*R.n+_*R.s+2≤M*(R.r+_*(M+1))-M^2/2 <;>
      change R.s≤M*(M+1) at tail <;> nlinarith only [basic,tail]
  · apply List.all_eq_true.mpr
    intro i hi
    have lt : i<3 := List.mem_range.mp hi
    apply decide_eq_true
    rw [show (parameters x.D x.m x.region .momentThree).p=numeratorBudget x.D x.region from rfl]
    simpa only [powerBudget,row,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Rule.order,show (3:ℤ)+1-((i:ℤ)+1)=3-(i:ℤ) by ring]
      using middle ⟨i,lt⟩

namespace Rounded
private theorem slack :
    let z := zStar
    let a := nodeLimit z
    let k := cost .momentThree z
    0<a ∧ k<a ∧ k<widthLimit z-2*a ∧ ∀ i : Fin 3, 2*a<capacityLimit (i.val+1) z := by
  intro z a k
  obtain ⟨lo,hi⟩ := zStar_interval
  change 1/6<z at lo
  change z<1/5 at hi
  have zp : 0<z := by linarith
  have sq : 0<z^2 := sq_pos_of_pos zp
  have amin : 1/40<a := by
    dsimp only [a,nodeLimit]
    nlinarith only [lo,hi,mul_pos (show 0<z-1/6 by linarith) (show 0<1-7*z/2 by linarith)]
  have klim : k<1/50 := by
    dsimp only [k]
    rw [(three_profiles z).2,max_eq_left (by linarith : 0≤6*z-1)]
    nlinarith only [mul_pos (show 0<1/5-(6*z-1) by linarith) (show 0<1/5+(6*z-1) by linarith)]
  have gap : widthLimit z-2*a=4*z^2 := by dsimp [widthLimit,nodeLimit,a]; ring
  refine ⟨by linarith,by linarith,?_,?_⟩
  · rw [gap]
    nlinarith only [klim,mul_pos (show 0<z-1/6 by linarith) (show 0<z+1/6 by linarith)]
  · intro i
    fin_cases i <;> norm_num [capacityLimit,a,nodeLimit] <;>
      simp only [max_eq_right (show 3*z-1≤0 by linarith),max_eq_right (show 4*z-1≤0 by linarith),
        max_eq_right (show 5*z-1≤0 by linarith),zero_pow (by decide : 2≠0),zero_div,sub_zero] <;> nlinarith only [sq]

private theorem nodes3 : Fits 2 (fun x => (row .momentThree x).n) (fun x => nodeLimit x.z) :=
  nodes_fit .momentThree

private theorem eventually_middle (r : Region) (i : Fin 3) :
    ∀ᶠ t in atTop, let x := point r t
      2*(row .momentThree x).n+min 2 (3-(i:ℤ))*(row .momentThree x).s≤
        traceBudget x.m x.region (powerBudget (i.val+1) x) := by
  have left := ((const_fit 2).mul nodes3).add ((const_fit (min 2 (3-(i:ℤ)))).mul (tail_fit .momentThree))
  apply eventually_le r (u:=fun z => 2*nodeLimit z) (v:=capacityLimit (i.val+1))
    (left.congr (fun _ => rfl) (fun _ => by simp)) (trace_fit _)
  · unfold nodeLimit; fun_prop
  · unfold capacityLimit; fun_prop
  · exact slack.2.2.2 i

theorem eventually_admissible (r : Region) :
    ∀ᶠ t in atTop, admissible (degree t) (order t) r .momentThree=true := by
  let R := row .momentThree
  let n := fun x => (R x).n
  have hm := eventually_le r (const_fit 2).raise spatial_fit (u:=fun _ => 0) (v:=id)
    continuousAt_const continuousAt_id (by change 0<zStar; linarith [zStar_interval.1])
  have sp := eventually_le r ((const_fit 2).mul spatial_fit) speed_fit
    (u:=fun z => (2:ℤ)*z) (v:=fun z => 1-3*z) (by fun_prop) (by fun_prop) (by norm_num; linarith [zStar_interval.2])
  have last := eventually_le r (spatial_fit.sub (const_fit 1).raise) (power_fit 4)
    (u:=fun z => z-0) (v:=fun z => 1-(4:ℝ)*z) (by fun_prop) (by fun_prop) (by linarith [zStar_interval.2])
  have nh := eventually_le r (const_fit 2).raise.raise nodes3 (u:=fun _ => 0) (v:=nodeLimit)
    continuousAt_const (by unfold nodeLimit; fun_prop) slack.1
  have k := cost_fit .momentThree
  have ck : ContinuousAt (cost .momentThree) zStar := by
    change ContinuousAt (fun z => max (2*nodeLimit z-capacityLimit 4 z) 0) zStar
    unfold nodeLimit capacityLimit
    fun_prop
  have kn := eventually_le r k (nodes3.sub (const_fit 2).raise.raise) (u:=cost .momentThree) (v:=fun z => nodeLimit z-0)
    ck (by unfold nodeLimit; fun_prop) (by simpa using slack.2.1)
  have qfit : Fits 2 (fun x => (R x).q-n x) (fun x => widthLimit x.z-2*nodeLimit x.z) := by
    have raw := ((width_fit.sub ((const_fit 2).mul nodes3)).sub (tail_fit .momentThree)).sub (const_fit 1).raise.raise
    apply raw.congr
    · intro x
      change (R x).W-2*n x-(R x).s-1=(R x).W-1-2*n x-(R x).s+n x-n x
      ring
    · intro x
      norm_num
  have kq := eventually_le r k qfit (u:=cost .momentThree) (v:=fun z => widthLimit z-2*nodeLimit z)
    ck (by unfold widthLimit nodeLimit; fun_prop) slack.2.2.1
  have tails := eventually_le r (tail_fit .momentThree) (spatial_fit.mul (spatial_fit.add (const_fit 1).raise))
    (u:=fun _ => 0) (v:=fun z => z*(z+0)) continuousAt_const (by fun_prop)
    (by rw [add_zero]; exact mul_pos (by linarith [zStar_interval.1]) (by linarith [zStar_interval.1]))
  have middles := eventually_all.mpr (eventually_middle r)
  filter_upwards [hm,sp,last,nh,kn,kq,tails,middles] with t orderHi speed lastP nHi mark kor size mids
  let x := point r t
  have nu : r.nu≤2 := by cases r <;> decide
  have speed' : r.nu*(x.m:ℤ)≤(R x).r := (mul_le_mul_of_nonneg_right nu (Int.natCast_nonneg _)).trans speed
  have M : 2≤x.m := by exact_mod_cast orderHi
  have b : 4≤(R x).b := by
    have h := x.room
    have p : (x.D:ℤ)-1≤numeratorBudget x.D r := by
      cases r <;> simp [numeratorBudget]
      split_ifs <;> omega
    have cap := mul_le_mul_of_nonneg_right nu (Int.natCast_nonneg x.m)
    change 4≤numeratorBudget x.D r+1-r.nu*(x.m:ℤ)
    omega
  exact moment_three_admissible x ⟨M,by change (2*_)%2=0; simp⟩ speed' lastP nHi mark kor b size mids

end Rounded
end Waterdrop.Allocation
