module

public import Mathlib

/-! Analyticity of a uniquely selected admissible scalar root. Uniqueness
in an open set identifies the implicit branch without assuming continuity
of the selected root. -/

@[expose] public noncomputable section
namespace Waterdrop.ImplicitLevel
open Set Filter
open scoped Topology ContDiff

theorem smooth_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E × ℝ → ℝ} {p : E} {r d : ℝ} (smooth : ContDiffAt ℝ ω F (p,r))
    (sol : F (p,r)=0) (line : HasDerivAt (fun u => F (p,u)) d r) (hd : d≠0)
    {V : Set (E × ℝ)} (op : IsOpen V) (inside : (p,r)∈V) {select : E→ℝ}
    (unique : ∀ q∈V, F q=0 → q.2=select q.1) : ContDiffAt ℝ ω select p := by
  let G := fun q => F q/d
  have sm : ContDiffAt ℝ ω G (p,r) := smooth.div_const d
  have first : HasDerivAt (fun u => G (p,u)) 1 r := by simpa [G,hd] using line.div_const d
  have right : fderiv ℝ G (p,r) ∘L ContinuousLinearMap.inr ℝ E ℝ=ContinuousLinearMap.id ℝ ℝ := by
    have derivative := (sm.differentiableAt (by simp)).hasFDerivAt.comp r (hasFDerivAt_prodMk_right p r)
    refine derivative.unique ?_
    have iden : ContinuousLinearMap.toSpanSingleton ℝ (1:ℝ)=ContinuousLinearMap.id ℝ ℝ := by ext; simp
    rw [← iden]
    exact first.hasFDerivAt
  have inv : (fderiv ℝ G (p,r) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible :=
    right.symm ▸ ⟨ContinuousLinearEquiv.refl ℝ ℝ,rfl⟩
  let f := sm.implicitFunction (by simp) inv
  have sf := sm.contDiffAt_implicitFunction (by simp) inv
  have fp : f p=r := sm.implicitFunction_apply_self (by simp) inv
  have values : ∀ᶠ q in 𝓝 p, F (q,f q)=0 := by
    simpa [G,f,sol,hd] using sm.eventually_apply_implicitFunction (by simp) inv
  have good : ∀ᶠ q in 𝓝 p, (q,f q)∈V := by
    have cont : ContinuousAt (fun q => (q,f q)) p := continuousAt_id.prodMk sf.continuousAt
    apply cont
    exact op.mem_nhds (show (p,f p)∈V by rwa [fp])
  apply sf.congr_of_eventuallyEq
  filter_upwards [values,good] with q eq mem using (unique _ mem eq).symm

end Waterdrop.ImplicitLevel
