module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Signed endpoint and derivative margins on disjoint brackets about finitely
many simple interior zeros. These data pass directly to nearby C¹ families. -/

@[expose] public noncomputable section
namespace PlanarDynamics
open Set Filter Function
open scoped Topology ContDiff

/-- The widths, orientations and positive margin work simultaneously. No
assumption on zeros outside the selected brackets is needed. -/
structure SignedBrackets {I : Type*} (f : ℝ → ℝ) (a b : ℝ) (p : I → ℝ) where
  left : I → ℝ
  right : I → ℝ
  sign : I → ℝ
  margin : ℝ
  positive : 0 < margin
  orientation : ∀ i, sign i = 1 ∨ sign i = -1
  endpoints : ∀ i, a < left i ∧ left i < p i ∧ p i < right i ∧ right i < b
  disjoint : ∀ i j, i ≠ j → Disjoint (Icc (left i) (right i)) (Icc (left j) (right j))
  left_bound : ∀ i, margin ≤ -(sign i * f (left i))
  right_bound : ∀ i, margin ≤ sign i * f (right i)
  slope_bound : ∀ i x, x ∈ Icc (left i) (right i) → margin ≤ sign i * deriv f x

/-- Construct the brackets and their common margin from simple zeros and
ordinary C¹ regularity on the open interval. -/
theorem signedBrackets_of_simple_zeros {I : Type*} [Finite I] {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioo a b)) (p : I → ℝ) (hi : Injective p)
    (hp : ∀ i, p i ∈ Ioo a b) (hz : ∀ i, f (p i) = 0) (hd : ∀ i, deriv f (p i) ≠ 0) :
    Nonempty (SignedBrackets f a b p) := by
  let ξ (i : I) : ℝ := if 0 < deriv f (p i) then 1 else -1
  have orient (i : I) : ξ i = 1 ∨ ξ i = -1 := by unfold ξ; split_ifs <;> simp
  have height (i : I) : ξ i * deriv f (p i) = |deriv f (p i)| := by
    unfold ξ
    split_ifs with h
    · simp [abs_of_pos h]
    · simp [abs_of_nonpos (le_of_not_gt h)]
  have near (i : I) : ∀ᶠ r in 𝓝 (0:ℝ), a < p i-r ∧ p i+r < b ∧
      ∀ x ∈ Icc (p i-r) (p i+r), |deriv f (p i)|/2 < ξ i * deriv f x := by
    have dc : ContinuousAt (fun x => ξ i * deriv f x) (p i) := continuousAt_const.mul
      ((hf.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt (Ioo_mem_nhds (hp i).1 (hp i).2))
    have hn : {x | |deriv f (p i)|/2 < ξ i * deriv f x} ∈ 𝓝 (p i) :=
      dc (lt_mem_nhds (by change _ < ξ i * deriv f (p i); rw [height i]; exact half_lt_self (abs_pos.mpr (hd i))))
    obtain ⟨d,hd',hsub⟩ := Metric.mem_nhds_iff.mp hn
    filter_upwards [gt_mem_nhds hd',gt_mem_nhds (sub_pos.mpr (hp i).1),
      gt_mem_nhds (sub_pos.mpr (hp i).2)] with r hr ha hb
    refine ⟨by linarith,by linarith,fun x hx => hsub ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  have sep (i j : I) (hij : p i < p j) : ∀ᶠ r in 𝓝 (0:ℝ),
      Disjoint (Icc (p i-r) (p i+r)) (Icc (p j-r) (p j+r)) := by
    filter_upwards [gt_mem_nhds (half_pos (sub_pos.mpr hij))] with r hr
    exact Set.disjoint_left.mpr (fun x hi hj => by linarith [hi.2,hj.1])
  have sepAll : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i j, i ≠ j →
      Disjoint (Icc (p i-r) (p i+r)) (Icc (p j-r) (p j+r)) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i = j
    · exact .of_forall (fun _ h => (h he).elim)
    · rcases lt_or_gt_of_ne (hi.ne he) with hij | hji
      · exact (sep i j hij).mono (fun _ h _ => h)
      · exact (sep j i hji).mono (fun _ h _ => h.symm)
  have positive : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hn,hsep⟩ := (positive.and
    (((eventually_all.mpr near).and sepAll).filter_mono nhdsWithin_le_nhds)).exists
  let l := fun i => p i-r
  let u := fun i => p i+r
  have signs (i : I) : 0 < -(ξ i*f (l i)) ∧ 0 < ξ i*f (u i) := by
    have hl : l i < p i := sub_lt_self _ hr
    have hu : p i < u i := lt_add_of_pos_right _ hr
    have hsub : Icc (l i) (u i) ⊆ Ioo a b := fun x hx => ⟨(hn i).1.trans_le hx.1, hx.2.trans_lt (hn i).2.1⟩
    have mono : StrictMonoOn (fun x => ξ i*f x) (Icc (l i) (u i)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_const.mul (hf.continuousOn.mono hsub))
      intro x hx
      have mem := interior_subset hx
      have dx := (hf.contDiffAt (isOpen_Ioo.mem_nhds (hsub mem))).differentiableAt (by simp)
      change 0 < deriv (fun y => ξ i*f y) x
      rw [deriv_const_mul _ dx]
      exact (half_pos (abs_pos.mpr (hd i))).trans ((hn i).2.2 x mem)
    have h₁ := mono (left_mem_Icc.mpr (hl.trans hu).le) ⟨hl.le,hu.le⟩ hl
    have h₂ := mono ⟨hl.le,hu.le⟩ (right_mem_Icc.mpr (hl.trans hu).le) hu
    simp only [hz i,mul_zero] at h₁ h₂
    exact ⟨neg_pos.mpr h₁,h₂⟩
  have margins (i : I) : ∀ᶠ η in 𝓝 (0:ℝ), η < -(ξ i*f (l i)) ∧ η < ξ i*f (u i) ∧
      η < |deriv f (p i)|/2 := (gt_mem_nhds (signs i).1).and ((gt_mem_nhds (signs i).2).and
        (gt_mem_nhds (half_pos (abs_pos.mpr (hd i)))))
  obtain ⟨η,hη,hm⟩ := (positive.and
    ((eventually_all.mpr margins).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨⟨l,u,ξ,η,hη,orient,fun i => ⟨(hn i).1,sub_lt_self _ hr,lt_add_of_pos_right _ hr,(hn i).2.1⟩,
    hsep,fun i => (hm i).1.le,fun i => (hm i).2.1.le,fun i x hx => ((hm i).2.2.trans ((hn i).2.2 x hx)).le⟩⟩

namespace SignedBrackets
variable {I : Type*} {a b : ℝ} {f g : ℝ → ℝ} {p : I → ℝ} (B : SignedBrackets f a b p)

/-- On the same intervals the signed endpoint and slope margins survive
an error less than half the original margin. The comparison derivative is
the ordinary derivative in the window coordinate. -/
def perturb (hv : ∀ i x, x ∈ Icc (B.left i) (B.right i) → |g x - f x| < B.margin/2)
    (hd : ∀ i x, x ∈ Icc (B.left i) (B.right i) → |deriv g x - deriv f x| < B.margin/2) :
    SignedBrackets g a b p := by
  have error (i : I) {x y : ℝ} (he : |x-y| < B.margin/2) :
      -(B.margin/2) < B.sign i*x-B.sign i*y ∧ B.sign i*x-B.sign i*y < B.margin/2 := by
    apply abs_lt.mp
    rw [← mul_sub,abs_mul]
    rcases B.orientation i with h|h <;> simpa only [h,abs_neg,abs_one,one_mul] using he
  refine ⟨B.left,B.right,B.sign,B.margin/2,half_pos B.positive,B.orientation,B.endpoints,B.disjoint,?_,?_,?_⟩
  · intro i
    have e := B.endpoints i
    have h := error i (hv i _ (left_mem_Icc.mpr (e.2.1.trans e.2.2.1).le))
    linarith [B.left_bound i,h.2]
  · intro i
    have e := B.endpoints i
    have h := error i (hv i _ (right_mem_Icc.mpr (e.2.1.trans e.2.2.1).le))
    linarith [B.right_bound i,h.1]
  · intro i x hx
    linarith [(error i (hd i x hx)).1,B.slope_bound i x hx]

/-- Each bracket contains an actual nondegenerate zero, and disjointness
keeps the witnesses pairwise distinct. -/
theorem simple_zeros (hc : ∀ i, ContinuousOn f (Icc (B.left i) (B.right i))) :
    ∃ q : I → ℝ, Injective q ∧ ∀ i, q i ∈ Ioo (B.left i) (B.right i) ∧ f (q i) = 0 ∧ deriv f (q i) ≠ 0 := by
  have ex (i : I) : ∃ x ∈ Ioo (B.left i) (B.right i), f x = 0 := by
    have e := B.endpoints i
    have lo : B.sign i * f (B.left i) < 0 := by linarith [B.left_bound i, B.positive]
    have hi : 0 < B.sign i * f (B.right i) := B.positive.trans_le (B.right_bound i)
    obtain ⟨x,hx,he⟩ := intermediate_value_Ioo (f := fun z => B.sign i * f z)
      (e.2.1.trans e.2.2.1).le (continuousOn_const.mul (hc i)) (show (0:ℝ) ∈ Ioo _ _ from ⟨lo,hi⟩)
    have sn : B.sign i ≠ 0 := by rcases B.orientation i with h|h <;> simp [h]
    exact ⟨x,hx,(mul_eq_zero.mp he).resolve_left sn⟩
  choose q hq hz using ex
  refine ⟨q,?_,fun i => ⟨hq i,hz i,?_⟩⟩
  · intro i j he
    by_contra hn
    exact Set.disjoint_left.mp (B.disjoint i j hn) (Ioo_subset_Icc_self (hq i)) (he ▸ Ioo_subset_Icc_self (hq j))
  · intro h
    have hc := B.positive.trans_le (B.slope_bound i (q i) (Ioo_subset_Icc_self (hq i)))
    simp [h] at hc

end SignedBrackets
end PlanarDynamics
