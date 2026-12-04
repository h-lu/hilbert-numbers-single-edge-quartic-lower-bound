module

public import Waterdrop.Allocation.BudgetLimits
public import Waterdrop.Allocation.MarkedCount

/-! Uniform reduction of the actual integer count, including the ceiling,
last-slot deficiency, odd-degree saving and marked-node sum. -/

@[expose] public noncomputable section
namespace Waterdrop.Allocation
namespace BudgetPoint

def nodes (q : Rule) (z : ℝ) :=
  if q.usesMoments then nodeLimit z else min (nodeLimit z) (capacityLimit (q.order+1) z/2)
def cost (q : Rule) (z : ℝ) :=
  if q.usesMoments then max (2*nodes q z-capacityLimit (q.order+1) z) 0 else 0
def objective (q : Rule) (z : ℝ) :=
  let v := nodes q z
  let u := cost q z
  v*(widthLimit z+((q.order:ℝ)/2-5/4)*v)-u*v+u^2/2

abbrev row (q : Rule) (x : BudgetPoint) := parameters x.D x.m x.region q
private theorem zero_fit (n : ℕ) : Fits n (fun _ => 0) (fun _ => 0) := by
  simpa [ApproximationScale.Grade] using scale.constant 0

theorem last_fit (q : Rule) :
    Fits 2 (fun x => (row q x).last) (fun x => capacityLimit (q.order+1) x.z) := by
  apply (trace_fit (q.order+1)).congr _ (fun _ => rfl)
  intro x
  simp [row,parameters,powerBudget]

theorem nodes_fit (q : Rule) : Fits 2 (fun x => (row q x).n) (fun x => nodes q x.z) := by
  by_cases moments : q.usesMoments=true
  · apply node_fit.congr (fun _ => by simp [row,parameters,nodeBudget,moments]) (fun _ => by simp [nodes,moments])
  · simpa [row,parameters,nodeBudget,nodes,moments] using node_fit.min ((last_fit q).half (by decide))

theorem cost_fit (q : Rule) : Fits 2 (fun x => (row q x).k) (fun x => cost q x.z) := by
  by_cases moments : q.usesMoments=true
  · have raw := ((const_fit 2).mul (nodes_fit q)).sub (last_fit q)
    have shift : Fits 2 (fun x => 2*(row q x).n-(row q x).last-(row q x).correction)
        (fun x => 2*nodes q x.z-capacityLimit (q.order+1) x.z) := by
      apply raw.bounded_change (by decide) (M:=1) zero_le_one
      intro x
      push_cast
      simp only [sub_sub_cancel_left,abs_neg]
      dsimp only [row,parameters]
      split_ifs <;> norm_num
    exact (shift.max (zero_fit 2)).congr (fun x => by simp [row,parameters,moments])
      (fun _ => by simp [cost,moments])
  · simpa [row,parameters,cost,moments] using zero_fit 2

theorem tail_fit (q : Rule) : Fits 2 (fun x => (row q x).s) (fun _ => 0) := by
  let den := fun x => (row q x).b+2
  have denFit := ((numerator_fit.add (const_fit 1).raise).sub (nu_fit.mul spatial_fit)).add (const_fit 2).raise
  have raw := (width_fit.sub ((const_fit 2).mul (nodes_fit q))).add denFit.raise
  have lower (x : BudgetPoint) : scale.size x≤2*(den x:ℝ) := by
    have room := x.room
    have lo : (x.D:ℤ)-1≤numeratorBudget x.D x.region := by
      cases x.region <;> simp [numeratorBudget]
      split_ifs <;> omega
    change (x.D:ℝ)≤2*((den x:ℤ):ℝ)
    have bound : (x.D:ℤ)≤2*den x := by
      dsimp only [den,row,parameters]
      cases reg : x.region <;> simp only [reg,Region.nu] at lo ⊢ <;> omega
    exact_mod_cast bound
  apply (raw.quotient_lower_order (g:=den) lower).congr _ (fun _ => rfl)
  intro x
  change (_+_)/_=_/_
  congr 1
  change (row q x).W-2*(row q x).n+((row q x).b+2) = (row q x).W-1-2*(row q x).n+2+((row q x).b+2)-1
  ring

theorem qstar_fit (q : Rule) : Fits 2 (fun x => (row q x).qStar)
    (fun x => widthLimit x.z-nodes q x.z) := by
  have raw := ((width_fit.sub (nodes_fit q)).sub (tail_fit q)).sub (const_fit 1).raise.raise
  have base : Fits 2 (fun x => (row q x).q) (fun x => widthLimit x.z-nodes q x.z) := by
    apply raw.congr
    · intro x
      change ((row q x).W-(row q x).n)-(row q x).s-1 = (row q x).W-1-2*(row q x).n-(row q x).s+(row q x).n
      ring
    · intro x
      simp
  apply base.bounded_change (by decide) (M:=1) zero_le_one
  intro x
  change |(((row q x).q+_ : ℤ):ℝ)-((row q x).q:ℝ)|≤1
  split_ifs <;> push_cast <;> norm_num

private def signedMarks (n : ℤ) := (n^2+4*n-(if n%2=0 then 12 else 5))/2/2

private theorem signedMarks_eq {n : ℤ} (hn : 2≤n) :
    signedMarks n=(((marked n.toNat).map (·+2)).sum:ℕ) := by
  have e := marked_sum_exact (n:=n.toNat) (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0≤n)] at e
  have parity : n.toNat%2=0 ↔ n%2=0 := by omega
  simp only [parity] at e
  unfold signedMarks
  omega

private theorem marks_fit (q : Rule) : Fits 4 (fun x => signedMarks (row q x).n)
    (fun x => (nodes q x.z)^2/4) := by
  have n := nodes_fit q
  have pre := (n.mul n).add ((const_fit 4).mul n).raise.raise
  have pre' : Fits 4 (fun x => (row q x).n^2+4*(row q x).n-(if (row q x).n%2=0 then 12 else 5))
      (fun x => (nodes q x.z)^2) := by
    apply ApproximationScale.Grade.bounded_change (f:=fun x => (row q x).n^2+4*(row q x).n)
      (by decide) (pre.congr (fun _ => by simp [pow_two]) (fun _ => by simp [pow_two])) (M:=12) (by norm_num)
    intro x
    split_ifs <;> push_cast <;> norm_num
  exact ((pre'.half (by decide)).half (by decide)).congr (fun _ => rfl) (fun _ => by ring)

private def extendedCount (R : Row) (q : Rule) :=
  R.n*R.qStar-R.n*(R.n-1)/2+R.qStar-R.n+2+signedMarks R.n+
    (q.order:ℤ)*R.n*(R.n+1)/2-R.k*(2*R.n-R.k+1)/2

private theorem count_fit (q : Rule) : Fits 4 (fun x => extendedCount (row q x) q)
    (fun x => objective q x.z) := by
  have n := nodes_fit q
  have k := cost_fit q
  have qs := qstar_fit q
  have one := (const_fit 1).raise.raise
  have pair := (n.mul (n.sub one)).half (by decide)
  have block := (((const_fit q.order).mul n).mul (n.add one)).half (by decide)
  have suffix := (k.mul ((((const_fit 2).mul n).sub k).add one)).half (by decide)
  have total := ((((((((n.mul qs).sub pair).add qs.raise.raise).sub n.raise.raise).add
    (const_fit 2).raise.raise.raise.raise).add (marks_fit q)).add block).sub suffix)
  exact total.congr (fun _ => rfl) (fun _ => by simp only [objective,Int.cast_natCast,Int.cast_ofNat]; ring)

/-- The constant covers every counted grid point, including both regions,
before maximizing over the integer rows. -/
theorem count_error (q : Rule) : ∃ C≥0, ∀ x : BudgetPoint, 2≤(row q x).n →
    |(rowCount (row q x) q:ℝ)/(x.D:ℝ)^4-objective q x.z|≤C/(x.D:ℝ) := by
  obtain ⟨C,cp,bound⟩ := count_fit q
  refine ⟨C,cp,fun x hn => ?_⟩
  have eq : extendedCount (row q x) q=rowCount (row q x) q := by
    simp only [extendedCount,rowCount,signedMarks_eq hn]
  exact eq ▸ (bound x).2.2

end BudgetPoint
end Waterdrop.Allocation
