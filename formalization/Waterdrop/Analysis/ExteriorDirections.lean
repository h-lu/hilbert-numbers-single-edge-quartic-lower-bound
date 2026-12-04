module

public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Tactic

/-! A uniform angular margin from a transverse leading form on a compact
set of directions. Elimination of the free multiplier leaves a single
continuous determinant, including the two component errors as parameters. -/

@[expose] public noncomputable section
namespace Waterdrop.ExteriorDirections
open Set Filter
open scoped Topology

abbrev Pair := ℝ×ℝ

theorem compact_margin {K : Set Pair} (compact : IsCompact K) (a : ℕ)
    (H : ℝ→Pair→Pair) (cont : Continuous (Function.uncurry H))
    (transverse : ∀ w∈K, (H 0 w).1*w.1^a+(H 0 w).2*w.2^a≠0) :
    ∃ η>0, ∀ u : ℝ, |u|<η → ∀ w∈K, ∀ t : ℝ,
      η≤max |t*(H u w).1-w.2^a| |t*(H u w).2+w.1^a| := by
  let F := fun v : (ℝ×Pair)×Pair =>
    (H v.1.1 v.2).1*(v.2.1^a-v.1.2.2)+(H v.1.1 v.2).2*(v.2.2^a+v.1.2.1)
  have field : Continuous (fun v : (ℝ×Pair)×Pair => H v.1.1 v.2) :=
    cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have ct : Continuous F := by dsimp [F]; fun_prop
  have near : ∀ᶠ e : ℝ×Pair in 𝓝 0, ∀ w∈K, F (e,w)≠0 := by
    apply compact.eventually_forall_of_forall_eventually
    intro w hw
    exact ct.continuousAt (x:=((0:ℝ×Pair),w)) |>.eventually_ne (by simpa [F] using transverse w hw : F (0,w)≠0)
  obtain ⟨η,pos,keep⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨η,pos,?_⟩
  intro u small w hw t
  by_contra! bad
  obtain ⟨a₁,a₂⟩ := max_lt_iff.mp bad
  let e : ℝ×Pair := (u,t*(H u w).1-w.2^a,t*(H u w).2+w.1^a)
  have loc : e∈Metric.ball 0 η := by
    simp only [e,Metric.mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,max_lt_iff]
    exact ⟨small,a₁,a₂⟩
  exact keep loc w hw (by dsimp [F,e]; ring)

theorem unit_cone_compact (δ : ℝ) :
    IsCompact {w : Pair | |w.1|≤1 ∧ |w.2|≤1 ∧ δ≤|w.1|} := by
  have cap : IsCompact ((Icc (-1:ℝ) 1) ×ˢ (Icc (-1:ℝ) 1)) := isCompact_Icc.prod isCompact_Icc
  have closed : IsClosed {w : Pair | δ≤|w.1|} := isClosed_le continuous_const continuous_fst.abs
  convert cap.inter_right closed using 1
  ext w
  simp only [mem_ofPred_eq,mem_inter_iff,mem_prod,mem_Icc,abs_le]
  tauto

/-- In a vertical cone the two alternatives on the gradient exclude an
opposing power direction. The bound is independent of the multiplier. -/
theorem vertical_margin {X Y A B t : ℝ} {a : ℕ} (odd : Odd a) (small : |X|≤1/2)
    (unit : |Y|=1) (tp : 0≤t)
    (negative : Y<0 → 0≤A) (positive : 0<Y → 0<A → A≤|B|) :
    1/4≤max |t*A-Y^a| |t*B+X^a| := by
  have a1 : 1≤a := by obtain ⟨k,e⟩ := odd; omega
  have pow : |X^a|≤1/2 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) small _).trans (by
      simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)≤1) a1)
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp unit with y|y
  · subst Y
    by_contra! bad
    obtain ⟨low,high⟩ := max_lt_iff.mp bad
    have first := (abs_lt.mp low).1
    rw [one_pow] at first
    have ap : 0<A := by by_contra! h; linarith [mul_nonpos_of_nonneg_of_nonpos tp h]
    have prod := mul_le_mul_of_nonneg_left (positive one_pos ap) tp
    have tri := abs_sub (t*B+X^a) (X^a)
    rw [add_sub_cancel_right,abs_mul,abs_of_nonneg tp] at tri
    linarith
  · subst Y
    have sign := mul_nonneg tp (negative (by norm_num))
    rw [odd.neg_one_pow]
    exact (show 1/4≤|t*A-(-1)| from by rw [abs_of_nonneg (by linarith)]; linarith).trans (le_max_left ..)

end Waterdrop.ExteriorDirections
