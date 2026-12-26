module

public import Waterdrop.Analysis.ComponentTrapping
public import Waterdrop.Dynamics.EquilibriumContinuation
public import Waterdrop.Dynamics.ReturnCycles

@[expose] public section

/-! The common interior equilibrium and two exterior saddles for the
actual closed flights, using their confinement between positive regular levels. -/

noncomputable section
namespace Waterdrop
open Set Filter Hilbert16Target PlaneCurvature Lens ConvexLevels PlanarDynamics
open scoped Topology ContDiff

def EquilibriaPlaced {ι : Type*} (X : PolynomialVectorField) (O : ι→Set Plane) (q a b : Plane) : Prop :=
  OneNest q O ∧ ∀ i, equilibria X ∩ connectedComponentIn (O i)ᶜ q={q} ∧
    a∉O i ∧ b∉O i ∧ a∉connectedComponentIn (O i)ᶜ q ∧ b∉connectedComponentIn (O i)ᶜ q

theorem LocalEquilibria.place_in_bands {ι : Type*} {X K q a b} (eqs : LocalEquilibria X K q a b)
    {Ω : Set Plane} {H : Plane→ℝ} {c : Plane} {O : ι→Set Plane} {l u : ι→ℝ}
    (nest : OneNest c O) (covered : Ω⊆K)
    (lower : ∀ i, DiskLevel Ω H c (l i)) (upper : ∀ i, DiskLevel Ω H c (u i))
    (central : ∀ i, c∈above Ω H (u i)) (band : ∀ i z, z∈O i → z∈Ω ∧ H z∈Ioo (l i) (u i))
    (whereabouts : ∀ i, q∈above Ω H (u i) ∧ H a<l i ∧ H b<l i) : EquilibriaPlaced X O q a b := by
  have inner (i) : q∈connectedComponentIn (O i)ᶜ c :=
    (upper i).inner_subset_component (central i) (fun z hz => (band i z hz).2.2.le) (whereabouts i).1
  refine ⟨oneNest_change_point nest inner,?_⟩
  intro i
  have trap (z) (hz : z∈connectedComponentIn (O i)ᶜ c) : z∈Ω ∧ l i≤H z := by
    apply (lower i).traps_bounded_component (O:=O i) (fun w hw => ⟨(band i w hw).1,(band i w hw).2.1⟩)
    exact (connectedComponentIn_eq hz) ▸ (nest.2.1 i).2.1
  have la := (whereabouts i).2.1
  have lb := (whereabouts i).2.2
  have outA : a∉connectedComponentIn (O i)ᶜ c := fun hz => la.not_ge (trap a hz).2
  have outB : b∉connectedComponentIn (O i)ᶜ c := fun hz => lb.not_ge (trap b hz).2
  rw [← connectedComponentIn_eq (inner i)]
  refine ⟨?_,fun ha => la.asymm (band i a ha).2.1,fun hb => lb.asymm (band i b hb).2.1,outA,outB⟩
  ext z
  constructor
  · rintro ⟨fixed,inside⟩
    have known : z∈({q,a,b}:Set Plane) := eqs.count ▸ (show z∈equilibria X ∩ K from ⟨fixed,covered (trap z inside).1⟩)
    rcases known with h|h|h
    · exact h
    · exact (outA (h ▸ inside)).elim
    · exact (outB (h ▸ inside)).elim
  · rintro rfl
    exact ⟨eqs.center,inner i⟩

theorem EquilibriumContinuation.place_cycles {ι : Type*} [Finite ι] {p : Parameters} {c : Plane}
    {A : Family} (E : EquilibriumContinuation A p c) (g : EnergyGeometry p c)
    {W : EnergyWindow (atPoint p.H c)} (R : SectionReturns g A W) {f : ℝ→ℝ} {input z : ι→ℝ}
    (B : SignedBrackets f 0 (atPoint p.H c) input) {q : ι→ℝ→ℝ} {δ : ℚ}
    (branches : R.CycleBranches z B.left B.right q δ)
    (nest : ∀ ε∈Ioo (0:ℝ) (δ:ℝ), OneNest c (fun i => R.turnImage ε (q i ε))) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), LocalEquilibria (A.field ε) E.K (E.q ε) (E.a ε) (E.b ε) ∧
      EquilibriaPlaced (A.field ε) (fun i => R.turnImage ε (q i ε)) (E.q ε) (E.a ε) (E.b ε) := by
  let Ω := lensSet (bottomGraph p.m p.d p.α p.θ)
  let H := atPoint p.H
  have ct : Continuous H := (smooth_atPoint p.H).continuous
  have tq : Tendsto E.q (𝓝 0) (𝓝 c) := by simpa only [E.initial.1] using E.analytic_germ.1.continuousAt.tendsto
  have ta : Tendsto E.a (𝓝 0) (𝓝 leftVertex) := by simpa only [E.initial.2.1] using E.analytic_germ.2.1.continuousAt.tendsto
  have tb : Tendsto E.b (𝓝 0) (𝓝 rightVertex) := by simpa only [E.initial.2.2] using E.analytic_germ.2.2.continuousAt.tendsto
  have ha : H leftVertex=0 := by simp [H,Parameters.H,atPoint,toReal,leftVertex]
  have hb : H rightVertex=0 := by simp [H,Parameters.H,atPoint,toReal,rightVertex]
  have loc (i) : ∀ᶠ ε in 𝓝 (0:ℝ), E.q ε∈above Ω H (B.right i) ∧ H (E.a ε)<B.left i ∧ H (E.b ε)<B.left i := by
    obtain ⟨lp,_,_,ur⟩ := B.endpoints i
    have up : ∀ᶠ ε in 𝓝 (0:ℝ), E.q ε∈above Ω H (B.right i) :=
      tq ((g.open_lens.inter (isOpen_lt continuous_const ct)).mem_nhds ⟨g.center_mem,ur⟩)
    have left : ∀ᶠ ε in 𝓝 (0:ℝ), H (E.a ε)<B.left i :=
      ((ct.tendsto _).comp ta) (gt_mem_nhds (show H leftVertex<B.left i by rwa [ha]))
    have right : ∀ᶠ ε in 𝓝 (0:ℝ), H (E.b ε)<B.left i :=
      ((ct.tendsto _).comp tb) (gt_mem_nhds (show H rightVertex<B.left i by rwa [hb]))
    exact up.and (left.and right)
  have dp : 0<(δ:ℝ) := by exact_mod_cast branches.threshold.1
  have interval : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε∈Ioo (0:ℝ) (δ:ℝ) :=
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin).and ((gt_mem_nhds dp).filter_mono nhdsWithin_le_nhds)
  filter_upwards [E.nearby.filter_mono nhdsWithin_le_nhds,(eventually_all.mpr loc).filter_mono nhdsWithin_le_nhds,
    interval] with ε localE place he
  refine ⟨localE,localE.place_in_bands (Ω:=Ω) (H:=H) (l:=B.left) (u:=B.right) (nest ε he)
    (fun _ hz => interior_subset (E.covers (subset_closure hz))) ?_ ?_ ?_ ?_ place⟩
  · intro i
    obtain ⟨lo,h1,h2,hi⟩ := B.endpoints i
    exact (g.levels _ ⟨lo,h1.trans (h2.trans hi)⟩).1
  · intro i
    obtain ⟨lo,h1,h2,hi⟩ := B.endpoints i
    exact (g.levels _ ⟨lo.trans (h1.trans h2),hi⟩).1
  · exact fun i => ⟨g.center_mem,(B.endpoints i).2.2.2⟩
  · intro i z hz
    exact ⟨(branches.bands ε he i z hz).1,(branches.bands ε he i z hz).2.1⟩

end Waterdrop
