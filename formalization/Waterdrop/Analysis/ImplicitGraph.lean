module

public import Waterdrop.Analysis.CompactBranch
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! A single analytic branch of a scalar perturbation of the identity near
the zero-parameter slice. All finite spatial derivatives converge uniformly
on compact intervals, including their endpoints. -/

@[expose] public noncomputable section
namespace Waterdrop.CompactBranch
open Filter Set
open scoped Topology ContDiff

/-- Analytic regularity of ordinary iterated derivatives in one coordinate. -/
theorem analyticAt_iterated_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × ℝ → ℝ} {q : P × ℝ} (hf : ContDiffAt ℝ ω f q) (k : ℕ) :
    ContDiffAt ℝ ω (fun y : P × ℝ => iteratedDeriv k (fun t => f (y.1,t)) y.2) q := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    let g := fun y : P × ℝ => iteratedDeriv k (fun t => f (y.1,t)) y.2
    have hd : ContDiffAt ℝ ω (fun y => fderiv ℝ g y (0,1)) q :=
      (ih.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const
    apply hd.congr_of_eventuallyEq
    filter_upwards [ih.eventually (by simp)] with y hy
    rw [iteratedDeriv_succ]
    exact deriv_slice (f := g) (hy.differentiableAt (by simp))

theorem uniform_iterated_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P × ℝ → ℝ} {p : P} {K : Set ℝ} (hK : IsCompact K)
    (hF : ∀ x ∈ K, ContDiffAt ℝ ω F (p,x)) (k : ℕ) :
    TendstoUniformlyOn (fun q => iteratedDeriv k (fun t => F (q,t)))
      (iteratedDeriv k (fun t => F (p,t))) (𝓝 p) K :=
  uniform_slice hK fun x hx => (analyticAt_iterated_slice (hF x hx) k).continuousAt

end Waterdrop.CompactBranch

namespace Waterdrop.ImplicitGraph
open Filter Set CompactBranch
open scoped Topology ContDiff

/-- Branch through the unperturbed graph of h for the equation
u + θ g(u) = h(x) + θ j(x). -/
def branch (g h j : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  nearest (fun p u => u+p.1*g u = h p.2+p.1*j p.2) (fun p => h p.2) q

theorem germ (g h j : ℝ → ℝ) (hg : ContDiff ℝ ω g) (hh : ContDiff ℝ ω h)
    (hj : ContDiff ℝ ω j) (x : ℝ) :
    ContDiffAt ℝ ω (branch g h j) (0,x) ∧
    ∀ᶠ q in 𝓝 ((0:ℝ),x), branch g h j q+q.1*g (branch g h j q) = h q.2+q.1*j q.2 := by
  let p : ℝ × ℝ := (0,x)
  let F := fun z : (ℝ × ℝ) × ℝ => z.2+z.1.1*g z.2-(h z.1.2+z.1.1*j z.1.2)
  have smooth : ContDiffAt ℝ ω F (p,h x) := by dsimp [F]; fun_prop
  have hzero : F (p,h x) = 0 := by simp [F,p]
  have line : HasFDerivAt (fun v => F (p,v)) (ContinuousLinearMap.id ℝ ℝ) (h x) := by
    simpa [F,p] using (hasFDerivAt_id (𝕜 := ℝ) (h x)).sub_const (h x)
  have iden : fderiv ℝ F (p,h x) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ =
      ContinuousLinearMap.id ℝ ℝ :=
    ((smooth.differentiableAt (by simp)).hasFDerivAt.comp (h x) (hasFDerivAt_prodMk_right p (h x))).unique line
  have hinv : (fderiv ℝ F (p,h x) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    rw [iden]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ,rfl⟩
  let f := smooth.implicitFunction (by simp) hinv
  have hf := smooth.contDiffAt_implicitFunction (by simp) hinv
  have sol : ∀ᶠ q in 𝓝 p, f q+q.1*g (f q) = h q.2+q.1*j q.2 := by
    simpa only [hzero,F,sub_eq_zero,f] using smooth.eventually_apply_implicitFunction (by simp) hinv
  have localEq : branch g h j =ᶠ[𝓝 p] f := by
    apply nearest_eq_local (hh.continuous.continuousAt.comp continuousAt_snd) hf.continuousAt
      (smooth.implicitFunction_apply_self (by simp) hinv) sol
    filter_upwards [smooth.eventually_apply_eq_iff_implicitFunction (by simp) hinv] with z hz he
    exact hz.mp (hzero ▸ sub_eq_zero.mpr he)
  exact ⟨hf.congr_of_eventuallyEq localEq,(localEq.and sol).mono fun q ⟨eqn,hq⟩ => eqn ▸ hq⟩

theorem zero_slice (g h j : ℝ → ℝ) (hg : ContDiff ℝ ω g) (hh : ContDiff ℝ ω h)
    (hj : ContDiff ℝ ω j) : (fun x => branch g h j (0,x)) = h := by
  funext x
  simpa using (germ g h j hg hh hj x).2.self_of_nhds

/-- The equation holds on neighborhoods of all points of the compact spatial
slice for one range of θ. These germs allow differentiation at both ends. -/
theorem uniform_germs (g h j : ℝ → ℝ) (hg : ContDiff ℝ ω g) (hh : ContDiff ℝ ω h)
    (hj : ContDiff ℝ ω j) {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∀ x ∈ K, ContDiffAt ℝ ω (branch g h j) (θ,x) ∧
      ∀ᶠ q in 𝓝 (θ,x), branch g h j q+q.1*g (branch g h j q) = h q.2+q.1*j q.2 := by
  apply hK.eventually_forall_of_forall_eventually
  intro x _
  obtain ⟨sm,eqn⟩ := germ g h j hg hh hj x
  exact (sm.eventually (by simp)).and (eventually_eventually_nhds.mpr eqn)

theorem uniform_jets (g h j : ℝ → ℝ) (hg : ContDiff ℝ ω g) (hh : ContDiff ℝ ω h)
    (hj : ContDiff ℝ ω j) {K : Set ℝ} (hK : IsCompact K) (k : ℕ) :
    TendstoUniformlyOn (fun θ => iteratedDeriv k (fun x => branch g h j (θ,x)))
      (iteratedDeriv k h) (𝓝 0) K := by
  simpa only [zero_slice g h j hg hh hj] using
    uniform_iterated_slice (F := branch g h j) hK (fun x _ => (germ g h j hg hh hj x).1) k

end Waterdrop.ImplicitGraph
