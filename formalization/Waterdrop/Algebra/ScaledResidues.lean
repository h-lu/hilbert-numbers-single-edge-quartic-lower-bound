module

public import Waterdrop.Algebra.SeparatedMoments

/-! Barycentric residues of a monic interpolant and the exact scaled finite
system of (3.5). The residues tend to zero under signed weight separation. -/

@[expose] public noncomputable section

namespace Waterdrop.ScaledResidues

open Polynomial Lagrange CenteredMoments OuterTests ScaleSeparation Filter
open scoped Polynomial BigOperators Topology

variable {ι β K : Type*}

section Exact

variable [DecidableEq ι] [Field K]

def residue (J : Finset ι) (a : ι → K) (p : K[X]) (j : ι) : K :=
  p.eval (a j) * nodalWeight J a j / a j

/-- Normalized monic interpolation with its exact simple-pole residues. -/
theorem quotient (J : Finset ι) (a : ι → K) (p : K[X]) (hp : p.Monic)
    (hd : p.natDegree = J.card) (ha : Set.InjOn a J) (hn : ∀ j ∈ J, a j ≠ 0)
    {z : K} (hz : ∀ j ∈ J, z ≠ a j) :
    p.eval z / (nodal J a).eval z = 1 + ∑ j ∈ J, residue J a p j * (a j/(z-a j)) := by
  have hdeg : p.degree = J.card := by rw [degree_eq_natDegree hp.ne_zero, hd]
  have hlt : (p - nodal J a).degree < J.card := by
    rw [← hdeg]
    exact degree_sub_lt_left (hdeg.trans degree_nodal.symm) hp.ne_zero (hp.trans nodal_monic.symm)
  have he := eq_interpolate_of_eval_eq (fun j ↦ p.eval (a j)) ha hlt (fun j hj ↦ by
    rw [eval_sub, eval_nodal_at_node hj, sub_zero])
  have hh := congrArg (Polynomial.eval z) he
  rw [eval_sub, eval_interpolate_not_at_node _ hz] at hh
  have heq : ∑ j ∈ J, nodalWeight J a j * (z-a j)⁻¹ * p.eval (a j) =
      ∑ j ∈ J, residue J a p j * (a j/(z-a j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    unfold residue
    field_simp [hn j hj, sub_ne_zero.mpr (hz j hj)]
  rw [heq] at hh
  apply (div_eq_iff (eval_nodal_not_at_node hz)).2
  linear_combination hh

def interaction (I J : Finset ι) (a w : ι → ℝ) (j i : ι) : ℝ :=
  -(w i / w j) * (Lagrange.basis J a j).eval (a i) *
    (adjusted I J a j).eval (a i) * ((a i-a j)/a j)

def kernelEntry (a : ι → ℝ) (i j : ι) : ℝ := a j / (a i-a j)

theorem residue_equation {I J : Finset ι} (hdj : Disjoint I J) (a w : ι → ℝ)
    (ha : Set.InjOn a (↑(I∪J) : Set ι)) (hn : ∀ j ∈ J, a j ≠ 0 ∧ w j ≠ 0)
    (hS : divisorSum I J a ≠ 0) {p : ℝ[X]} {c : ℝ}
    (hm : ∀ m ≤ J.card, NodeMoments.moment (I∪J) a (fun i ↦ w i*p.eval (a i)-c) m = 0)
    {j : ι} (hj : j ∈ J) :
    residue J a p j = ∑ i ∈ I, interaction I J a w j i * (p.eval (a i)/(nodal J a).eval (a i)) := by
  have haJ := ha.mono Finset.subset_union_right
  have hU : (I∪J).Nonempty := ⟨j, Finset.mem_union_right _ hj⟩
  let v := fun i ↦ w i*p.eval (a i)
  let q := adjusted I J a j
  have he := ((moments_iff_centered _ hU a v c J.card).1 hm).2 q
    (adjusted_degree I J a haJ hj) (adjusted_mean hdj a haJ hj hS)
  have hout : ∑ l ∈ J, v l*q.eval (a l) = v j := by
    rw [Finset.sum_congr rfl (fun l hl ↦ congrArg (v l * ·) (adjusted_outer I J a haJ hj hl))]
    simp [hj, mul_ite]
  rw [test, Finset.sum_union hdj, hout] at he
  have hin (i : ι) (hi : i ∈ I) (l : ι) (hl : l ∈ J) : a i ≠ a l := fun eq ↦
    Finset.disjoint_left.mp hdj hi ((ha (Finset.mem_union_left _ hi)
      (Finset.mem_union_right _ hl) eq).symm ▸ hl)
  have rewriteSum : ∑ i ∈ I, interaction I J a w j i * (p.eval (a i)/(nodal J a).eval (a i)) =
      (-(nodalWeight J a j) / a j / w j) * ∑ i ∈ I, v i * q.eval (a i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [interaction, eval_basis_not_at_node hj (hin i hi j hj)]
    dsimp only [v, q]
    field_simp [(hn j hj).1, (hn j hj).2, sub_ne_zero.mpr (hin i hi j hj),
      eval_nodal_not_at_node (hin i hi)]
  rw [rewriteSum, show ∑ i ∈ I, v i*q.eval (a i) = -v j by linarith]
  dsimp [residue, v]
  field_simp [(hn j hj).1, (hn j hj).2]

end Exact

section Limits

variable [LinearOrder ι] {f : Filter β} {I J : Finset ι} {a w : β → ι → ℝ}

theorem kernelEntry_tendsto (h : Separated f (I∪J) a w)
    (hij : ∀ i ∈ I, ∀ j ∈ J, i < j) {i j : ι} (hi : i ∈ I) (hj : j ∈ J) :
    Tendsto (fun t ↦ kernelEntry (a t) i j) f (𝓝 (-1)) := by
  have hrat := h.nodes i (Finset.mem_union_left _ hi) j (Finset.mem_union_right _ hj) (hij i hi j hj)
  have l : Tendsto (fun t ↦ (a t i / a t j-1)⁻¹) f (𝓝 (-1)) := by
    simpa using (hrat.sub_const 1).inv₀ (show (0:ℝ)-1 ≠ 0 by norm_num)
  apply l.congr'
  filter_upwards [h.nonzero] with t hn
  rw [kernelEntry, ← div_self (hn j (Finset.mem_union_right _ hj)).1, ← sub_div, inv_div]

theorem interaction_tendsto (h : Separated f (I∪J) a w)
    (hij : ∀ i ∈ I, ∀ j ∈ J, i < j) (hne : I.Nonempty) {i j : ι} (hi : i ∈ I) (hj : j ∈ J) :
    Tendsto (fun t ↦ interaction I J (a t) (w t) j i) f (𝓝 0) := by
  have iu : i ∈ I ∪ J := Finset.mem_union_left _ hi
  have ju : j ∈ I ∪ J := Finset.mem_union_right _ hj
  have frac := (h.nodes i iu j ju (hij i hi j hj)).sub_const 1
  have lim := ((((h.weights i iu j ju (hij i hi j hj)).neg.mul (cardinal_tendsto h hij hi hj)).mul
    (adjusted_tendsto h hij hne hi hj)).mul frac)
  simp only [neg_zero, zero_mul] at lim
  apply lim.congr'
  filter_upwards [h.nonzero] with t ht
  unfold interaction
  rw [sub_div, div_self (ht j ju).1]

omit [LinearOrder ι] in
private theorem row_bound (I : Finset ι) (row y : ι → ℝ) :
    |∑ i ∈ I, row i*y i| ≤ (∑ i ∈ I, |row i|) * ∑ i ∈ I, |y i| := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l _ ↦ abs_nonneg (y l)) hi)
    (abs_nonneg _)

def total (I J : Finset ι) (E : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, |E i j|

omit [LinearOrder ι] in
/-- A two-row perturbation estimate, including empty outer index sets. -/
theorem system_bound (I J : Finset ι) (E W : ι → ι → ℝ) (x y : ι → ℝ)
    (hx : ∀ j ∈ J, x j = ∑ i ∈ I, E j i * y i)
    (hy : ∀ i ∈ I, y i = 1+∑ j ∈ J, W i j * x j)
    (hsmall : total J I E * total I J W ≤ 1/2) :
    ∑ j ∈ J, |x j| ≤ 2*(I.card:ℝ)*total J I E := by
  let X := ∑ j ∈ J, |x j|
  let Y := ∑ i ∈ I, |y i|
  let e := total J I E
  let b := total I J W
  have hX : X ≤ e*Y := by
    dsimp [X, e, total]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [hx j hj]
    exact row_bound I _ _
  have hY : Y ≤ I.card + b*X := by
    dsimp [Y, b, total]
    rw [Finset.sum_mul, show (I.card:ℝ) = ∑ _i ∈ I, (1:ℝ) by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [hy i hi]
    exact (abs_add_le ..).trans (by simpa using add_le_add_left (row_bound J (W i) x) 1)
  have e0 : 0 ≤ e := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have X0 : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have eb : e*b ≤ 1/2 := hsmall
  have ineq := hX.trans (mul_le_mul_of_nonneg_left hY e0)
  have ebX := mul_le_mul_of_nonneg_right eb X0
  change X ≤ 2*(I.card:ℝ)*e
  nlinarith only [ineq, ebX]

/-- Every scaled outer residue of the actual solution tends to zero. -/
theorem residue_tendsto (h : Separated f (I∪J) a w)
    (hij : ∀ i ∈ I, ∀ j ∈ J, i < j) (hne : I.Nonempty)
    (p : β → ℝ[X]) (c : β → ℝ) (hsol : ∀ᶠ t in f, (p t).Monic ∧ (p t).natDegree = J.card ∧
      ∀ m ≤ J.card, NodeMoments.moment (I∪J) (a t) (fun i ↦ w t i*(p t).eval (a t i)-c t) m = 0)
    {j : ι} (hj : j ∈ J) : Tendsto (fun t ↦ residue J (a t) (p t) j) f (𝓝 0) := by
  let E := fun t ↦ interaction I J (a t) (w t)
  let W := fun t ↦ kernelEntry (a t)
  have hE : Tendsto (fun t ↦ total J I (E t)) f (𝓝 0) := by
    simpa [total, E] using tendsto_finsetSum J (fun j hj ↦
      tendsto_finsetSum I (fun i hi ↦ (interaction_tendsto h hij hne hi hj).abs))
  have hW : Tendsto (fun t ↦ total I J (W t)) f (𝓝 (∑ _i ∈ I, ∑ _j ∈ J, |(-1:ℝ)|)) :=
    tendsto_finsetSum I (fun i hi ↦ tendsto_finsetSum J
      (fun j hj ↦ (kernelEntry_tendsto h hij hi hj).abs))
  have hEW : Tendsto (fun t ↦ total J I (E t) * total I J (W t)) f (𝓝 0) := by
    simpa using hE.mul hW
  have hsmall := hEW.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)
  have hdj : Disjoint I J := Finset.disjoint_left.mpr fun i hi hj ↦ (lt_irrefl i) (hij i hi i hj)
  have bound : ∀ᶠ t in f, |residue J (a t) (p t) j| ≤ 2*(I.card:ℝ)*total J I (E t) := by
    filter_upwards [hsmall, hsol, h.distinct, h.nonzero, divisor_sum_eventually_ne h hij hne]
      with t ht hs ha hn hd
    let x := residue J (a t) (p t)
    let y := fun i ↦ (p t).eval (a t i)/(nodal J (a t)).eval (a t i)
    have hh (l : ι) (hl : l ∈ J) : x l = ∑ i ∈ I, E t l i*y i :=
      residue_equation hdj _ _ ha (fun l hl ↦ hn l (Finset.mem_union_right _ hl)) hd hs.2.2 hl
    have hh' (i : ι) (hi : i ∈ I) : y i = 1+∑ l ∈ J, W t i l*x l := by
      have hin (l : ι) (hl : l ∈ J) : a t i ≠ a t l := fun he ↦
        (ne_of_lt (hij i hi l hl)) (ha (Finset.mem_union_left _ hi) (Finset.mem_union_right _ hl) he)
      exact (quotient J (a t) (p t) hs.1 hs.2.1 (ha.mono Finset.subset_union_right)
        (fun l hl ↦ (hn l (Finset.mem_union_right _ hl)).1) hin).trans (by simp [W, x, kernelEntry, mul_comm])
    exact (Finset.single_le_sum (fun l _ ↦ abs_nonneg (x l)) hj).trans
      (system_bound I J (E t) (W t) x y hh hh' ht)
  have lim : Tendsto (fun t ↦ 2*(I.card:ℝ)*total J I (E t)) f (𝓝 0) := by
    simpa using hE.const_mul (2*(I.card:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using lim.neg) lim
  · filter_upwards [bound] with t ht
    linarith [neg_abs_le (residue J (a t) (p t) j)]
  · filter_upwards [bound] with t ht using (le_abs_self _).trans ht

end Limits

end Waterdrop.ScaledResidues
