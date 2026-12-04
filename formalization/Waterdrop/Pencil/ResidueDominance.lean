module

public import Waterdrop.Pencil.ResidueHierarchy
public import Waterdrop.Pencil.ResidueProfile

/-! Dominance in the ordinary upper residue sum with one real window
derivative. The interpolation quotient is evaluated at the moving root. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Finset Filter Complex ResidueWeights
open scoped Polynomial Topology

private theorem ratio_regular {n k h : ℕ} {p : ℝ → ℝ[X]} {τ : ℝ} {v : ℂ}
    (away : ∀ i<n, (τ:ℂ)^(n-h)*v ≠ (fixedNode n τ i:ℂ)) :
    DifferentiableAt ℂ (UniformScales.ratio n k h (fun i => nodeSign n (i+1)) p τ) v := by
  unfold UniformScales.ratio
  simp only [← eval_map]
  let e := (τ:ℂ)^(n-h)
  have sc : DifferentiableAt ℂ (fun z => e*z) v := differentiableAt_id.const_mul _
  apply ((Polynomial.differentiableAt _).comp v sc).div ((Polynomial.differentiableAt _).comp v sc)
  exact eval_nodal_not_at_node fun i hi => away i (mem_Ico.mp hi).2

private theorem pull_regular {n s h : ℕ} (hh : h<n) {η : ℝ} (hη : 0<η) (γ : ℝ)
    (g : ℝ → ℝ) (hg : Continuous g) (u : ℝ) :
    ∀ᶠ x : ℝ × ℝ in windowFilter u,
      x.1 ≠ 0 ∧ (pencilAt n s η γ x.1 (g x.2)).IsRoot (movingPole n s h η γ x.1 (g x.2)) ∧
      movingValue n s h η γ x.1 (g x.2) ≠ 0 ∧
      ∀ i<n, movingPole n s h η γ x.1 (g x.2) ≠ (fixedNode n x.1 i:ℂ) := by
  have lim : Tendsto (fun x : ℝ × ℝ => (x.1,g x.2)) (windowFilter u) (𝓝 (0,g u)) :=
    (tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds (hg.continuousAt.tendsto.comp tendsto_snd)
  filter_upwards [lim.eventually (moving_regular (s := s) hh hη γ (g u)),
    tendsto_fst.eventually (self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0))] with x reg pos
  have nz := (show 0<x.1 from pos).ne'
  exact ⟨nz,reg nz⟩

/-- Pull the complex C¹ estimates of the *same* monic interpolant through
the genuine R03 branch and a smooth real window coordinate. -/
theorem moving_interpolant_limit {n s k h : ℕ} (hh : h<n) {η : ℝ} (hη : 0<η) (γ : ℝ)
    {p : ℝ → ℝ[X]} (limits : InterpolantLimits n k p) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (u : ℝ) :
    WindowLimit (fun τ x => UniformScales.ratio n k h (fun i => nodeSign n (i+1)) p τ
      (movingValue n s h η γ τ (g x))) (fun _ => 1) u := by
  let v := fun x : ℝ × ℝ => movingValue n s h η γ x.1 (g x.2)
  let a := v (0,u)
  let R := UniformScales.ratio n k h (fun i => nodeSign n (i+1)) p
  have smooth : ContDiffAt ℝ 1 v (0,u) := (movingValue_smooth (s := s) hh hη γ (g u)).comp
    (f := fun x : ℝ × ℝ => (x.1,g x.2)) (0,u) (contDiff_fst.prodMk (hg.comp contDiff_snd)).contDiffAt
  have V := WindowLimit.of_smooth smooth
  have base : a = limitingNode n h η (g u) := movingValue_zero hh hη γ (g u)
  have nz : a≠0 := base ▸ limitingNode_ne_zero hη _
  have nc : a≠(nodeSign n (h+1):ℂ) := base ▸ limitingNode_ne_sign hη _
  have near : {z : ℂ | z≠0 ∧ z≠(nodeSign n (h+1):ℂ)} ∈ 𝓝 a :=
    (continuousAt_id.eventually_ne nz).and (continuousAt_id.eventually_ne nc)
  obtain ⟨r,hr,allowed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp near
  obtain ⟨val,slope⟩ := limits h hh _ (isCompact_closedBall a r) (fun _ hz => allowed hz)
  have inside := V.value.eventually (Metric.closedBall_mem_nhds a hr)
  have pull {H : ℝ → ℂ → ℂ} {c : ℂ} (h : TendstoUniformlyOn H (fun _ => c) (𝓝[>] (0:ℝ))
      (Metric.closedBall a r)) : Tendsto (fun x : ℝ × ℝ => H x.1 (v x)) (windowFilter u) (𝓝 c) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tendsto_fst.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε),inside] with x hx hv
    simpa only [dist_comm (H x.1 (v x)) c] using hx (v x) hv
  have derivative : ∀ᶠ x : ℝ × ℝ in windowFilter u,
      HasDerivAt (fun y => R x.1 (v (x.1,y)))
        (deriv (R x.1) (v x) * deriv (fun y => v (x.1,y)) x.2) x.2 := by
    filter_upwards [V.regular,pull_regular (s := s) hh hη γ g hg.continuous u] with x dv data
    exact (ratio_regular (p := p) (k := k) data.2.2.2).hasDerivAt.comp x.2 dv.hasDerivAt
  refine ⟨contDiffAt_const,derivative.mono (fun _ h => h.differentiableAt),pull val,?_⟩
  have dlim := (pull slope).mul V.slope
  simp only [zero_mul] at dlim
  rw [deriv_const]
  exact dlim.congr' (derivative.mono fun _ h => h.deriv.symm)

def ordinaryResidue (n s L q i : ℕ) (η γ : ℝ) (p : ℝ → ℝ[X]) (τ t : ℝ) :=
  movingResidue n s L i η γ τ t (lift (X^q*p τ))

theorem ordinaryResidue_limit {n s L k q h : ℕ} (hh : h<n) (hL : 0<L)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q) {η : ℝ} (hη : 0<η) (γ : ℝ)
    {p : ℝ → ℝ[X]} (limits : InterpolantLimits n k p) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (u : ℝ) :
    WindowLimit (fun τ x => ordinaryResidue n s L q h η γ p τ (g x)/(residueScale n L k q h τ : ℂ))
      (fun x => residueModel n L k q h η (g x)) u := by
  have a := (moving_interpolant_limit (s := s) hh hη γ limits g hg u).mul
    (branchProfile_limit (s := s) (L := L) hh hη γ budget g hg u)
  simp only [one_mul] at a
  apply a.congr
  filter_upwards [pull_regular (s := s) hh hη γ g hg.continuous u] with x hx
  exact (movingResidue_normalization hh hL budget hx.1 p hx.2.1 hx.2.2.2 hx.2.2.1).symm

theorem smallerResidue_limit {n s L k q i h : ℕ} (small : i<h) (hh : h<n) (hL : 0<L)
    (budget : (∑ j ∈ range n, multiplicity n L k j) ≤ q) {η : ℝ} (hη : 0<η) (γ : ℝ)
    {p : ℝ → ℝ[X]} (limits : InterpolantLimits n k p) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (u : ℝ) :
    WindowLimit (fun τ x => ordinaryResidue n s L q i η γ p τ (g x)/(residueScale n L k q h τ : ℂ))
      (fun _ => 0) u := by
  have scale := continuous_ofReal.continuousAt.tendsto.comp (residueScale_ratio_tendsto small hh budget)
  simp only [ofReal_zero,Function.comp_def,ofReal_div] at scale
  have a := (ordinaryResidue_limit (s := s) (small.trans hh) hL budget hη γ limits g hg u).mul
    (WindowLimit.scale scale)
  simp only [mul_zero] at a
  apply a.congr
  filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0))] with x ht
  exact div_mul_div_cancel₀ (ofReal_ne_zero.mpr (residueScale_ne (show 0<x.1 from ht).ne'))

theorem activeLabels_nonempty {n : ℕ} (hn : 0<n) (j : ℕ) : (activeLabels n j).Nonempty := by
  refine ⟨0,mem_filter.mpr ⟨mem_range.mpr hn,?_,Nat.zero_le j⟩⟩
  simp [Allocation.marked]

def largestActive (n j : ℕ) := (activeLabels n j).sup id

theorem largestActive_mem {n : ℕ} (hn : 0<n) (j : ℕ) : largestActive n j ∈ activeLabels n j := by
  rw [largestActive,← sup'_eq_sup (activeLabels_nonempty hn j)]
  exact max'_mem ..

/-- The largest active label alone survives in the complex upper residue
sum. This is a value and derivative limit, through every positive real scale. -/
theorem upperResidue_limit {n s L k q : ℕ} (hn : 0<n) (hL : 0<L)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q) {η : ℝ} (hη : 0<η) (γ : ℝ)
    {p : ℝ → ℝ[X]} (limits : InterpolantLimits n k p) (j : ℕ)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (u : ℝ) :
    let h := largestActive n j
    WindowLimit (fun τ x => (∑ i ∈ activeLabels n j, ordinaryResidue n s L q i η γ p τ (g x)) /
      (residueScale n L k q h τ:ℂ)) (fun x => residueModel n L k q h η (g x)) u := by
  let h := largestActive n j
  have hm : h ∈ activeLabels n j := largestActive_mem hn j
  have hh : h<n := mem_range.mp (mem_filter.mp hm).1
  let F := fun i τ x => ordinaryResidue n s L q i η γ p τ (g x)/(residueScale n L k q h τ:ℂ)
  let M := fun (i : ℕ) (x : ℝ) => if i=h then residueModel n L k q h η (g x) else 0
  have each (i : ℕ) (hi : i ∈ activeLabels n j) : WindowLimit (F i) (M i) u := by
    by_cases eqn : i=h
    · subst i
      simpa only [F,M,ite_true] using ordinaryResidue_limit (s := s) hh hL budget hη γ limits g hg u
    · have le : i≤h := le_sup (f := id) hi
      simpa only [M,F,ite_eq_right eqn] using smallerResidue_limit (s := s) (lt_of_le_of_ne le eqn) hh hL budget hη γ limits g hg u
  have res := WindowLimit.sum (activeLabels n j) F M each
  simpa only [F,M,sum_ite_eq',hm,ite_true,← sum_div] using res

end Waterdrop.Pencil
