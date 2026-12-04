module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic

/-! Selecting compatible implicit branches and taking uniform limits of their
input derivatives on a compact set. -/

@[expose] public noncomputable section
namespace Waterdrop.CompactBranch
open Filter Set
open scoped Topology

/-- Select a solution nearest a reference value whenever the minimum exists. -/
def nearest {P E : Type*} [PseudoMetricSpace E] (root : P → E → Prop)
    (reference : P → E) (p : P) : E := by
  classical
  exact if h : ∃ x, root p x ∧ ∀ y, root p y → dist x (reference p) ≤ dist y (reference p)
    then h.choose else reference p

/-- A continuous local solution with a unique graph at the reference point
is the nearest solution on a neighborhood. This identifies overlapping germs
without choosing a covering of the parameter domain. -/
theorem nearest_eq_local {P E : Type*} [TopologicalSpace P] [PseudoMetricSpace E]
    {root : P → E → Prop} {reference f : P → E} {p : P}
    (href : ContinuousAt reference p) (hf : ContinuousAt f p) (same : f p = reference p)
    (solves : ∀ᶠ q in 𝓝 p, root q (f q))
    (unique : ∀ᶠ z : P × E in 𝓝 (p,reference p), root z.1 z.2 → f z.1 = z.2) :
    nearest root reference =ᶠ[𝓝 p] f := by
  classical
  rw [nhds_prod_eq] at unique
  obtain ⟨U,hU,V,hV,box⟩ := Filter.mem_prod_iff.mp unique
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp hV
  have center : ∀ᶠ q in 𝓝 p, dist (reference q) (reference p) < r/2 :=
    (Metric.tendsto_nhds.mp href.tendsto) _ (half_pos hr)
  have near : ∀ᶠ q in 𝓝 p, dist (f q) (reference q) < r/2 :=
    (hf.dist href).eventually_lt continuousAt_const (by simp [same,hr])
  filter_upwards [hU,center,near,solves] with q inU close approx sol
  have only (y : E) (hy : root q y) (bound : dist y (reference q) ≤ dist (f q) (reference q)) :
      f q = y := by
    have d := dist_triangle y (reference q) (reference p)
    exact box (show (q,y) ∈ U ×ˢ V from ⟨inU,ball (by rw [Metric.mem_ball]; linarith)⟩) hy
  have best : ∃ x, root q x ∧ ∀ y, root q y → dist x (reference q) ≤ dist y (reference q) := by
    refine ⟨f q,sol,?_⟩
    intro y hy
    by_contra! bad
    exact bad.ne (congrArg (fun x => dist x (reference q)) (only y hy bad.le).symm)
  simp only [nearest,dite_eq_left best]
  exact (only _ best.choose_spec.1 (best.choose_spec.2 _ sol)).symm

/-- Joint continuity along a compact parameter slice gives a uniform slice limit. -/
theorem uniform_slice {P T E : Type*} [TopologicalSpace P] [TopologicalSpace T] [PseudoMetricSpace E]
    {p : P} {K : Set T} (hK : IsCompact K) {f : P × T → E}
    (h : ∀ t ∈ K, ContinuousAt f (p,t)) :
    TendstoUniformlyOn (fun q t => f (q,t)) (fun t => f (p,t)) (𝓝 p) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  apply hK.eventually_forall_of_forall_eventually
  intro t ht
  have slice : ContinuousAt (fun q : P × T => f (p,q.2)) (p,t) :=
    (h t ht).comp (f := fun q : P × T => (p,q.2)) (continuousAt_const.prodMk continuousAt_snd)
  exact (slice.dist (h t ht)).eventually_lt continuousAt_const (by simp [hε])

section Derivative
variable {𝕜 P E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : P × 𝕜 → E} {q : P × 𝕜}

/-- The input derivative is the second partial derivative of the joint map. -/
theorem deriv_slice (h : DifferentiableAt 𝕜 f q) :
    deriv (fun t => f (q.1,t)) q.2 = fderiv 𝕜 f q (0,1) := by
  have d := h.hasFDerivAt.comp (f := fun t => (q.1,t)) q.2 (hasFDerivAt_prodMk_right q.1 q.2)
  exact d.hasDerivAt.deriv

theorem continuousAt_input_deriv (h : ContDiffAt 𝕜 1 f q) :
    ContinuousAt (fun x : P × 𝕜 => deriv (fun t => f (x.1,t)) x.2) q := by
  have d : ContinuousAt (fun x => fderiv 𝕜 f x (0,1)) q :=
    (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  exact d.congr_of_eventuallyEq ((h.eventually (by simp)).mono fun _ hx =>
    deriv_slice (hx.differentiableAt (by simp)))

theorem uniform_input_deriv {p : P} {K : Set 𝕜} (hK : IsCompact K)
    (h : ∀ t ∈ K, ContDiffAt 𝕜 1 f (p,t)) :
    TendstoUniformlyOn (fun q => deriv (fun t => f (q,t)))
      (deriv (fun t => f (p,t))) (𝓝 p) K :=
  uniform_slice hK fun t ht => continuousAt_input_deriv (h t ht)

end Derivative
end Waterdrop.CompactBranch
