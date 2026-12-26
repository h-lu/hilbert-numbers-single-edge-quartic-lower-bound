module

public import Waterdrop.Lens.CriticalLevels

@[expose] public section

/-! Isolation at the two transverse vertices extends the count from the
closed lens to a compact neighborhood of that lens for the chosen field. -/

noncomputable section
namespace Waterdrop.Lens
open Set Filter Hilbert16Target PlaneCurvature
open scoped Topology

private theorem poly_cont (P : QPoly) : Continuous (atPoint P) :=
  ((AnalyticOnNhd.eval_mvPolynomial (toReal P)).contDiff (n := 1)).continuous

theorem vertex_isolated {p : Parameters} {v : Space} (vy : v 1=0)
    (dx : atPoint (MvPolynomial.pderiv 0 p.Δ) v≠0) :
    ∀ᶠ z in 𝓝 v, Critical p.H z → z=v := by
  let F := fun x : ℝ => atPoint p.Δ ![x,0]
  let u : Space := ![1,0]
  have path (t : ℝ) : ray v u t = ![v 0+t,0] := by
    funext i
    fin_cases i <;> simp [ray,u,vy]
  have along := atPoint_ray p.Δ v u 0
  rw [ray_zero] at along
  have first : HasDerivAt (fun t => F (v 0+t)) (atPoint (MvPolynomial.pderiv 0 p.Δ) v) 0 := by
    simpa [path,u,F] using along
  have punct : ∀ᶠ t in 𝓝[≠] (0:ℝ), F (v 0+t)≠0 := first.eventually_ne dx
  have around := eventually_nhdsWithin_iff.mp punct
  have ct : Continuous (fun z : Space => z 0-v 0) := (continuous_apply 0).sub continuous_const
  have st : Tendsto (fun z : Space => z 0-v 0) (𝓝 v) (𝓝 0) := by
    simpa only [sub_self] using ct.tendsto v
  have keep := (poly_cont (MvPolynomial.pderiv 0 p.Δ)).continuousAt.eventually_ne dx
  filter_upwards [st.eventually around,keep] with z roots reg
  intro crit
  have xy := crit.1
  have mul : -z 1*atPoint (MvPolynomial.pderiv 0 p.Δ) z=0 := by
    simpa [Parameters.H,atPoint,toReal,MvPolynomial.pderiv_X] using xy
  have zy : z 1=0 := neg_eq_zero.mp ((mul_eq_zero.mp mul).resolve_right reg)
  have gap := (chord_critical_iff p z zy).1 crit
  have chord : ![z 0,0]=z := by funext i; fin_cases i; rfl; exact zy.symm
  have zx : z 0=v 0 := by
    by_contra ne
    apply roots (show z 0-v 0 ∈ ({0}:Set ℝ)ᶜ from sub_ne_zero.mpr ne)
    simpa [F,chord] using gap
  funext i
  fin_cases i
  · exact zx
  · exact zy.trans vy.symm

theorem EnergyGeometry.critical_neighborhood {p : Parameters} {c : Space} (geo : EnergyGeometry p c) :
    ∃ K : Set Space, IsCompact K ∧ closure (lensSet (bottomGraph p.m p.d p.α p.θ)) ⊆ interior K ∧
      {z∈K | Critical p.H z}={c,leftVertex,rightVertex} := by
  let Ω := lensSet (bottomGraph p.m p.d p.α p.θ)
  let V : Set Space := {c,leftVertex,rightVertex}
  let S := {z : Space | Critical p.H z → z∈V}
  have classified {z : Space} (hz : z∈closure Ω) (crit : Critical p.H z) : z∈V := by
    change z∈{c,leftVertex,rightVertex}
    rw [← geo.closed_critical]
    exact ⟨hz,crit⟩
  have coords : ∀ v∈V, v∈closure Ω ∧ Critical p.H v := by
    intro v hv
    change v∈{c,leftVertex,rightVertex} at hv
    rw [← geo.closed_critical] at hv
    exact hv
  have closed : IsClosed {z | Critical p.H z} := (isClosed_eq (poly_cont _) continuous_const).inter
    (isClosed_eq (poly_cont _) continuous_const)
  have thick : closure Ω ⊆ interior S := by
    intro z hz
    rw [mem_interior_iff_mem_nhds]
    by_cases crit : Critical p.H z
    · rcases classified hz crit with e|e|e
      · subst z
        filter_upwards [geo.open_lens.mem_nhds geo.center_mem] with w hw using
          fun cr => classified (subset_closure hw) cr
      · subst z
        filter_upwards [vertex_isolated (v := leftVertex) rfl geo.transverse_vertices.1] with w hw using
          fun cr => Or.inr (Or.inl (hw cr))
      · subst z
        filter_upwards [vertex_isolated (v := rightVertex) rfl geo.transverse_vertices.2] with w hw using
          fun cr => Or.inr (Or.inr (hw cr))
    · exact mem_of_superset (closed.isOpen_compl.mem_nhds crit) (fun _ h no => (h no).elim)
  obtain ⟨K,compact,inner,outer⟩ := exists_compact_between geo.compact_closure isOpen_interior thick
  refine ⟨K,compact,inner,Subset.antisymm (fun _ hz => (interior_subset (outer hz.1) : _∈S) hz.2) ?_⟩
  intro v hv
  obtain ⟨loc,crit⟩ := coords v hv
  exact ⟨interior_subset (inner loc),crit⟩

theorem EnergyGeometry.center_hessian_pos {p : Parameters} {c : Space} (geo : EnergyGeometry p c) :
    0<Matrix.det (fun i j : Fin 2 => atPoint (MvPolynomial.pderiv j (MvPolynomial.pderiv i p.H)) c) := by
  have hc := hessian_det_pos (P := toReal p.H) geo.center_curvature
  simpa only [atPoint,second,slopeAt,toReal,MvPolynomial.pderiv_map] using hc

end Waterdrop.Lens
