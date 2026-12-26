module

public import Waterdrop.Analysis.CompactBranch
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Compact-uniform limits of real input derivatives. The scale parameter
only approaches from the right and need not enter a family continuously. -/

@[expose] public noncomputable section
namespace Waterdrop
open Filter Set
open scoped Topology Uniformity

abbrev windowFilter (u : ℝ) := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 u

structure WindowLimit (F : ℝ → ℝ → ℂ) (g : ℝ → ℂ) (u : ℝ) : Prop where
  model : ContDiffAt ℝ 1 g u
  regular : ∀ᶠ x : ℝ × ℝ in windowFilter u, DifferentiableAt ℝ (F x.1) x.2
  value : Tendsto (fun x : ℝ × ℝ => F x.1 x.2) (windowFilter u) (𝓝 (g u))
  slope : Tendsto (fun x : ℝ × ℝ => deriv (F x.1) x.2) (windowFilter u) (𝓝 (deriv g u))

namespace WindowLimit
variable {F G : ℝ → ℝ → ℂ} {f g : ℝ → ℂ} {u : ℝ}

theorem toSlice (u : ℝ) : Tendsto (id : ℝ × ℝ → ℝ × ℝ) (windowFilter u) (𝓝 (0,u)) :=
  (tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_snd

theorem of_smooth {F : ℝ × ℝ → ℂ} (h : ContDiffAt ℝ 1 F (0,u)) :
    WindowLimit (fun τ t => F (τ,t)) (fun t => F (0,t)) u := by
  have incl (q : ℝ × ℝ) : ContDiff ℝ 1 (fun t : ℝ => (q.1,t)) := contDiff_const.prodMk contDiff_id
  refine ⟨h.comp u (incl (0,u)).contDiffAt,?_,h.continuousAt.tendsto.comp (toSlice u),
    (CompactBranch.continuousAt_input_deriv h).tendsto.comp (toSlice u)⟩
  filter_upwards [(toSlice u).eventually (h.eventually (by simp))] with q hq
  exact (hq.comp q.2 (incl q).contDiffAt).differentiableAt (by simp)

theorem scale {a : ℝ → ℂ} {z : ℂ} (h : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 z)) :
    WindowLimit (fun τ _ => a τ) (fun _ => z) u :=
  ⟨contDiffAt_const,.of_forall fun _ => differentiableAt_const _,h.comp tendsto_fst,by simp⟩

theorem add (a : WindowLimit F f u) (b : WindowLimit G g u) :
    WindowLimit (fun τ t => F τ t+G τ t) (fun t => f t+g t) u := by
  refine ⟨a.model.add b.model,a.regular.and b.regular |>.mono fun _ ⟨x,y⟩ => x.add y,
    a.value.add b.value,?_⟩
  rw [deriv_fun_add (a.model.differentiableAt (by simp)) (b.model.differentiableAt (by simp))]
  apply (a.slope.add b.slope).congr'
  filter_upwards [a.regular,b.regular] with q x y
  exact (deriv_fun_add x y).symm

theorem mul (a : WindowLimit F f u) (b : WindowLimit G g u) :
    WindowLimit (fun τ t => F τ t*G τ t) (fun t => f t*g t) u := by
  refine ⟨a.model.mul b.model,a.regular.and b.regular |>.mono fun _ ⟨x,y⟩ => x.mul y,
    a.value.mul b.value,?_⟩
  rw [deriv_fun_mul (a.model.differentiableAt (by simp)) (b.model.differentiableAt (by simp))]
  apply ((a.slope.mul b.value).add (a.value.mul b.slope)).congr'
  filter_upwards [a.regular,b.regular] with q x y
  exact (deriv_fun_mul x y).symm

theorem congr (a : WindowLimit F f u) (h : ∀ᶠ q : ℝ × ℝ in windowFilter u, F q.1 q.2 = G q.1 q.2) :
    WindowLimit G f u := by
  obtain ⟨pa,ha,pb,hb,eqn⟩ := eventually_prod_iff.mp h
  have loc : ∀ᶠ q : ℝ × ℝ in windowFilter u, F q.1 =ᶠ[𝓝 q.2] G q.1 :=
    eventually_prod_iff.mpr ⟨_,ha,_,hb.eventually_nhds,fun {_} hx {_} hy => hy.mono (fun _ h' => eqn hx h')⟩
  exact ⟨a.model,(a.regular.and loc).mono fun _ ⟨x,e⟩ => x.congr_of_eventuallyEq e.symm,
    a.value.congr' h,a.slope.congr' (loc.mono fun _ e => e.deriv_eq)⟩

theorem sum {ι : Type*} (I : Finset ι) (F : ι → ℝ → ℝ → ℂ) (g : ι → ℝ → ℂ)
    (h : ∀ i ∈ I, WindowLimit (F i) (g i) u) :
    WindowLimit (fun τ t => ∑ i ∈ I, F i τ t) (fun t => ∑ i ∈ I, g i t) u := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (scale (u := u) (tendsto_const_nhds (x := (0:ℂ))))
  | insert i I hi ih =>
    simpa [hi] using (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem uniform_of_joint {E : Type*} [PseudoMetricSpace E] {K : Set ℝ} (hK : IsCompact K)
    {A : ℝ → ℝ → E} {a : ℝ → E} (c : ∀ t ∈ K, ContinuousAt a t)
      (v : ∀ t ∈ K, Tendsto (fun x : ℝ × ℝ => A x.1 x.2) (windowFilter t) (𝓝 (a t))) :
      TendstoUniformlyOn A a (𝓝[>] (0:ℝ)) K := by
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro t ht
    have joint := ((c t ht).tendsto.comp (tendsto_snd (f := 𝓝[>] (0:ℝ)))).prodMk_nhds (v t ht)
    exact (joint.mono_left (Filter.prod_mono_right _ nhdsWithin_le_nhds)).mono_right (nhds_le_uniformity _)

/-- Both convergences have one uniform scale threshold on a compact window. -/
theorem uniform {K : Set ℝ} (hK : IsCompact K) (h : ∀ t ∈ K, WindowLimit F g t) :
    TendstoUniformlyOn F g (𝓝[>] (0:ℝ)) K ∧
    TendstoUniformlyOn (fun τ => deriv (F τ)) (deriv g) (𝓝[>] (0:ℝ)) K := by
  exact ⟨uniform_of_joint hK (fun t ht => (h t ht).model.continuousAt) (fun t ht => (h t ht).value),
    uniform_of_joint hK (fun t ht => (by
      simpa only [fderiv_apply_one_eq_deriv] using ((h t ht).model.continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := (1:ℝ))))) (fun t ht => (h t ht).slope)⟩

/-- Taking the real part commutes with the input derivative, also at the
endpoints of a closed window (the derivatives are ambient derivatives). -/
theorem uniform_real {K : Set ℝ} (hK : IsCompact K) (h : ∀ t ∈ K, WindowLimit F g t) :
    TendstoUniformlyOn (fun τ t => (F τ t).re) (fun t => (g t).re) (𝓝[>] (0:ℝ)) K ∧
    TendstoUniformlyOn (fun τ => deriv (fun t => (F τ t).re))
      (deriv (fun t => (g t).re)) (𝓝[>] (0:ℝ)) K := by
  have reDer {a : ℝ → ℂ} {x : ℝ} (da : DifferentiableAt ℝ a x) :
      deriv (fun y => (a y).re) x = (deriv a x).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x da.hasDerivAt).deriv
  have smooth (t : ℝ) (ht : t ∈ K) : ContDiffAt ℝ 1 (fun y => (g y).re) t :=
    Complex.reCLM.contDiff.contDiffAt.comp t (h t ht).model
  refine ⟨uniform_of_joint hK (fun t ht => (smooth t ht).continuousAt)
    (fun t ht => Complex.continuous_re.continuousAt.tendsto.comp (h t ht).value),
    uniform_of_joint hK (fun t ht => ?_) (fun t ht => ?_)⟩
  · simpa only [fderiv_apply_one_eq_deriv] using
      ((smooth t ht).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := (1:ℝ)))
  · rw [reDer ((h t ht).model.differentiableAt (by simp))]
    exact (Complex.continuous_re.continuousAt.tendsto.comp (h t ht).slope).congr'
      ((h t ht).regular.mono fun _ d => (reDer d).symm)

end WindowLimit
end Waterdrop
