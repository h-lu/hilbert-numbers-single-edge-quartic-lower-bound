module

public import Waterdrop.Analysis.CompactBranch
public import Waterdrop.Algebra.PencilVelocity
public import Waterdrop.Pencil.WeightPhases
public import Mathlib.Analysis.Complex.RealDeriv

/-! A single normalized branch for each geometric scale in (A.1), its
simplicity in the original pencil and its compact-uniform real input derivative. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Filter Finset Complex Set
open scoped Polynomial Topology

def normalizedBranch (n s h : ℕ) (Z c : ℕ → ℂ) (γ : ℂ) : ℂ × ℂ → ℂ :=
  CompactBranch.nearest (fun q v => normalized n s h Z c γ q.1 q.2 v = 0)
    (fun q => rootLimit (c h) (Z h) (Z (h+1)) q.2)

/-- The same selection has the local holomorphic graph at each regular input.
The neighborhood includes complex scales and complex inputs. -/
theorem normalizedBranch_germ {n s h : ℕ} (hh : h<n) (Z c : ℕ → ℂ) (γ t : ℂ)
    (hc : ∀ i<n, c i ≠ 0) (before : t ≠ Z h) (after : t ≠ Z (h+1)) :
    let f := normalizedBranch n s h Z c γ
    f (0,t) = rootLimit (c h) (Z h) (Z (h+1)) t ∧ ContDiffAt ℂ 1 f (0,t) ∧
      ∀ᶠ q in 𝓝 ((0,t) : ℂ × ℂ), normalized n s h Z c γ q.1 q.2 (f q) = 0 := by
  obtain ⟨g,base,smooth,solves,unique⟩ := exists_normalized_branch (s := s) hh Z c γ t hc before after
  have ref : ContinuousAt (fun q : ℂ × ℂ => rootLimit (c h) (Z h) (Z (h+1)) q.2) (0,t) := by
    unfold rootLimit
    fun_prop (disch := exact sub_ne_zero.mpr after)
  have eqn := CompactBranch.nearest_eq_local (root := fun (q : ℂ × ℂ) v => normalized n s h Z c γ q.1 q.2 v = 0) ref smooth.continuousAt base solves
    (unique.mono fun _ hx => hx.mp)
  refine ⟨eqn.eq_of_nhds.trans base,smooth.congr_of_eventuallyEq eqn,?_⟩
  filter_upwards [eqn,solves] with q he hz
  change normalizedBranch n s h Z c γ q = g q at he
  rw [he]
  exact hz

/-- The moving zero avoids the fixed nodes and is simple as a zero of the
actual unscaled polynomial. The velocity identity uses its actual spatial
derivative and holds near the full complex input germ. -/
theorem normalizedBranch_simple {n s h : ℕ} (hh : h<n) (Z c : ℕ → ℂ) (γ t : ℂ)
    (hc : ∀ i<n, c i ≠ 0) (jumpNe : Z h ≠ Z (h+1)) (before : t ≠ Z h) (after : t ≠ Z (h+1)) :
    let f := normalizedBranch n s h Z c γ
    ∀ᶠ q : ℂ × ℂ in 𝓝 (0,t), q.1 ≠ 0 →
      let w := fun u => q.1^(n-h)*f (q.1,u)
      let p := pencilPoly n s Z c γ q.1 q.2
      let A := nodal (range n) (fun i => c i*q.1^(n-i))
      p.IsRoot (w q.2) ∧ A.eval (w q.2) ≠ 0 ∧ p.derivative.eval (w q.2) ≠ 0 ∧
      p.derivative.eval (w q.2) * deriv w q.2 = A.eval (w q.2) := by
  let f := normalizedBranch n s h Z c γ
  obtain ⟨base,smooth,solves⟩ := normalizedBranch_germ (s := s) hh Z c γ t hc before after
  have nz : f (0,t) ≠ 0 := by
    rw [show f (0,t) = _ from base]
    exact div_ne_zero (mul_ne_zero (hc h hh) (sub_ne_zero.mpr before)) (sub_ne_zero.mpr after)
  have nc : f (0,t) ≠ c h := by
    rw [show f (0,t) = _ from base, rootLimit, ne_eq, div_eq_iff (sub_ne_zero.mpr after)]
    intro bad
    exact jumpNe (by linear_combination -(mul_left_cancel₀ (hc h hh) bad))
  have avoids := scaled_avoids_nodes hh hc smooth.continuousAt nz nc
  have root : ∀ᶠ q : ℂ × ℂ in 𝓝 (0,t), q.1 ≠ 0 →
      (pencilPoly n s Z c γ q.1 q.2).IsRoot (q.1^(n-h)*f q) := by
    filter_upwards [avoids,solves] with q away hz hq
    exact (normalized_iff_pencil s hh Z c γ q.2 (f q) hq (away hq)).mp hz
  dsimp only
  filter_upwards [root,root.eventually_nhds,avoids,smooth.eventually (by simp)] with q hz nearby away sm hq
  let w := fun u => q.1^(n-h)*f (q.1,u)
  let a := fun i => c i*q.1^(n-i)
  let A := nodal (range n) a
  let F := HermiteJet.cleared (range n) a (jump Z) (Z 0) (tailPoly s γ)
  have val : A.eval (w q.2) ≠ 0 := eval_nodal_not_at_node fun i hi => away hq i (mem_range.mp hi)
  have dw : DifferentiableAt ℂ w q.2 := (sm.differentiableAt (by simp) |>.comp (f := fun u => (q.1,u))
    q.2 (hasFDerivAt_prodMk_right q.1 q.2).differentiableAt).const_mul _
  have hit : ∀ᶠ u in 𝓝 q.2, (F-C u*A).IsRoot (w u) := by
    have ct : ContinuousAt (fun u : ℂ => (q.1,u)) q.2 := continuousAt_const.prodMk continuousAt_id
    filter_upwards [ct.tendsto.eventually nearby] with u hu
    exact hu hq
  have speed := linear_pencil_velocity F A dw hit
  have simple : (F-C q.2*A).derivative.eval (w q.2) ≠ 0 := fun zero => val (by rw [← speed,zero,zero_mul])
  exact ⟨hz hq,val,simple,speed⟩

abbrev pencilAt (n s : ℕ) (η γ τ t : ℝ) :=
  pencilPoly n s (platform n η) (fun i => (nodeSign n (i+1):ℂ)) γ τ t

def movingValue (n s h : ℕ) (η γ τ t : ℝ) : ℂ :=
  normalizedBranch n s h (platform n η) (fun i => (nodeSign n (i+1):ℂ)) γ (τ,t)

def movingPole (n s h : ℕ) (η γ τ t : ℝ) : ℂ := (τ:ℂ)^(n-h)*movingValue n s h η γ τ t

private theorem signs_ne (n : ℕ) (i : ℕ) (_ : i<n) : (nodeSign n (i+1):ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (nodeSign_ne n _)

theorem real_ne_platform {η : ℝ} (hη : 0<η) (n i : ℕ) (t : ℝ) : (t:ℂ) ≠ platform n η i := by
  intro eq
  exact (mul_pos hη (height_pos n i)).ne' (congrArg im eq).symm

theorem platform_ne_next (n i : ℕ) (η : ℝ) : platform n η i ≠ platform n η (i+1) :=
  fun eq => ((center_mono n) (Nat.lt_succ_self i)).ne (congrArg re eq)

theorem movingValue_zero {n s h : ℕ} (hh : h<n) {η : ℝ} (hη : 0<η) (γ t : ℝ) :
    movingValue n s h η γ 0 t = limitingNode n h η t := by
  simpa only [movingValue,ofReal_zero,limitingNode] using
    (normalizedBranch_germ (s := s) hh _ _ γ (t:ℂ) (signs_ne n)
      (real_ne_platform hη n h t) (real_ne_platform hη n (h+1) t)).1

theorem movingValue_smooth {n s h : ℕ} (hh : h<n) {η : ℝ} (hη : 0<η) (γ t : ℝ) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => movingValue n s h η γ q.1 q.2) (0,t) := by
  have sm := (normalizedBranch_germ (s := s) hh _ _ γ (t:ℂ) (signs_ne n)
    (real_ne_platform hη n h t) (real_ne_platform hη n (h+1) t)).2.1
  have embed : ContDiff ℝ 1 (fun q : ℝ × ℝ => ((q.1:ℂ),(q.2:ℂ))) :=
    (ofRealCLM.contDiff.comp contDiff_fst).prodMk (ofRealCLM.contDiff.comp contDiff_snd)
  have realSm : ContDiffAt ℝ 1 (normalizedBranch n s h (platform n η) (fun i => (nodeSign n (i+1):ℂ)) γ)
      (((0:ℝ):ℂ),(t:ℂ)) := by
    simpa only [ofReal_zero] using sm.restrict_scalars ℝ
  exact realSm.comp (f := fun q : ℝ × ℝ => ((q.1:ℂ),(q.2:ℂ))) (0,t) embed.contDiffAt

theorem movingPole_germ {n s h : ℕ} (hh : h<n) {η : ℝ} (hη : 0<η) (γ t : ℝ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0,t), q.1 ≠ 0 →
      (pencilAt n s η γ q.1 q.2).IsRoot (movingPole n s h η γ q.1 q.2) ∧
      (pencilAt n s η γ q.1 q.2).derivative.eval (movingPole n s h η γ q.1 q.2) ≠ 0 := by
  have hh' := normalizedBranch_simple (s := s) hh _ _ γ (t:ℂ) (signs_ne n)
    (platform_ne_next n h η) (real_ne_platform hη n h t) (real_ne_platform hη n (h+1) t)
  have embed : Tendsto (fun q : ℝ × ℝ => ((q.1:ℂ),(q.2:ℂ))) (𝓝 (0,t)) (𝓝 (0,(t:ℂ))) := by
    have h : Continuous (fun q : ℝ × ℝ => ((q.1:ℂ),(q.2:ℂ))) := by fun_prop
    simpa only [ofReal_zero] using (h.continuousAt (x := (0,t))).tendsto
  filter_upwards [embed.eventually hh'] with q hv hq
  exact ⟨(hv (ofReal_ne_zero.mpr hq)).1,(hv (ofReal_ne_zero.mpr hq)).2.2.1⟩

/-- Uniform C¹ convergence over any compact real input set, also in a smooth
real input coordinate g. This includes the affine window coordinate u. -/
theorem uniform_moving_limit {n s h : ℕ} (hh : h<n) {η : ℝ} (hη : 0<η) (γ : ℝ)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun τ u => movingValue n s h η γ τ (g u))
      (fun u => limitingNode n h η (g u)) (𝓝 (0:ℝ)) K ∧
    TendstoUniformlyOn (fun τ => deriv (fun u => movingValue n s h η γ τ (g u)))
      (deriv (fun u => limitingNode n h η (g u))) (𝓝 (0:ℝ)) K := by
  let f := fun q : ℝ × ℝ => movingValue n s h η γ q.1 (g q.2)
  have maps : ContDiff ℝ 1 (fun q : ℝ × ℝ => (q.1,g q.2)) := contDiff_fst.prodMk (hg.comp contDiff_snd)
  have sm (u : ℝ) : ContDiffAt ℝ 1 f (0,u) :=
    (movingValue_smooth (s := s) hh hη γ (g u)).comp (f := fun q : ℝ × ℝ => (q.1,g q.2)) (0,u) maps.contDiffAt
  have eq : (fun u => f (0,u)) = (fun u => limitingNode n h η (g u)) := funext fun u =>
    movingValue_zero hh hη γ (g u)
  rw [← eq]
  exact ⟨CompactBranch.uniform_slice hK (fun u _ => (sm u).continuousAt),
    CompactBranch.uniform_input_deriv hK (fun u _ => sm u)⟩

end Waterdrop.Pencil
