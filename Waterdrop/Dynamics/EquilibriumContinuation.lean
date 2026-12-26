module

public import Waterdrop.Analysis.CompactZeroContinuation
public import Waterdrop.Dynamics.FieldLinearization
public import Waterdrop.Dynamics.GeometricWitness

@[expose] public section

/-! Smooth equilibrium branches for the same polynomial perturbation
and exhaustive classification on a fixed compact neighborhood of the closed lens. -/

noncomputable section
namespace Waterdrop
open Set Filter Hilbert16Target Lens PlaneCurvature
open scoped Topology ContDiff

structure LocalEquilibria (X : PolynomialVectorField) (K : Set Plane) (q a b : Plane) : Prop where
  count : equilibria X ∩ K={q,a,b}
  positive : 0<fieldDet X q
  left : Saddle X a
  right : Saddle X b
  distinct : q≠a ∧ q≠b ∧ a≠b

theorem LocalEquilibria.center {X K q a b} (data : LocalEquilibria X K q a b) : q∈equilibria X :=
  (show q∈equilibria X ∩ K from data.count.symm ▸ mem_insert _ _).1

structure EquilibriumContinuation (A : Family) (p : Parameters) (c : Plane) where
  K : Set Plane
  compact : IsCompact K
  covers : closure (lensSet (bottomGraph p.m p.d p.α p.θ))⊆interior K
  q : ℝ→Plane
  a : ℝ→Plane
  b : ℝ→Plane
  initial : q 0=c ∧ a 0=leftVertex ∧ b 0=rightVertex
  analytic_germ : ContDiffAt ℝ ω q 0 ∧ ContDiffAt ℝ ω a 0 ∧ ContDiffAt ℝ ω b 0
  nearby : ∀ᶠ ε in 𝓝 (0:ℝ), LocalEquilibria (A.field ε) K (q ε) (a ε) (b ε)

theorem EquilibriumContinuation.analytic_near {A : Family} {p : Parameters} {c : Plane}
    (E : EquilibriumContinuation A p c) :
    ∀ᶠ ε in 𝓝 (0:ℝ), AnalyticAt ℝ E.q ε ∧ AnalyticAt ℝ E.a ε ∧ AnalyticAt ℝ E.b ε :=
  E.analytic_germ.1.analyticAt.eventually_analyticAt.and
    (E.analytic_germ.2.1.analyticAt.eventually_analyticAt.and E.analytic_germ.2.2.analyticAt.eventually_analyticAt)

private theorem range_three {X : Type*} (v : Fin 3→X) : range v={v 0,v 1,v 2} := by
  ext x
  simp [Set.mem_range,Fin.exists_fin_succ,eq_comm]

theorem Lens.EnergyGeometry.continue_equilibria {p : Parameters} {c : Plane} (g : EnergyGeometry p c)
    (A : Family) (energy : A.H=p.H) (speed : ∀ z∈closure (lensSet (bottomGraph p.m p.d p.α p.θ)), 0<atPoint A.S z) :
    Nonempty (EquilibriumContinuation A p c) := by
  obtain ⟨left,right,K,compact,covers,_,count⟩ := g.field_neighborhood A energy speed
  let v : Fin 3→Plane := ![c,leftVertex,rightVertex]
  have vr : range v={c,leftVertex,rightVertex} := range_three v
  have inside (i) : v i∈interior K := by
    have hv : v i∈{z∈closure (lensSet (bottomGraph p.m p.d p.α p.θ)) | Critical p.H z} :=
      g.closed_critical.symm ▸ vr ▸ mem_range_self i
    exact covers hv.1
  have roots (z : Plane) (hz : z∈K) : fieldValue (A.field 0) z=0 ↔ z∈range v := by
    rw [vr,← count]
    exact ⟨fun h => ⟨h,hz⟩,fun h => h.1⟩
  have center : 0<fieldDet (A.field 0) c := by
    rw [A.drift_det_at_critical (energy.symm ▸ g.center_critical),energy]
    exact mul_pos (sq_pos_of_pos (speed _ (subset_closure g.center_mem))) g.center_hessian_pos
  have det (i) : fieldDet (A.field 0) (v i)≠0 := by
    fin_cases i
    · exact center.ne'
    · exact left.2.ne
    · exact right.2.ne
  obtain ⟨f,origin,exhaust⟩ := compact_implicit_zeros (t:=(0:ℝ)) (v:=v)
    (F:=fun x : ℝ×Plane => fieldValue (A.field x.1) x.2) compact A.smooth_field.continuous inside roots
    (n:=ω) (by simp) (fun _ => A.analytic_field.contDiffAt) (fun i => A.invertible_spatial_partial (det i))
  have limit (i) : Tendsto (f i) (𝓝 0) (𝓝 (v i)) := (origin i).1 ▸ (origin i).2.continuousAt.tendsto
  let J : ℝ×Plane→ℝ := fun x => fieldDet (A.field x.1) x.2
  have contJ : Continuous J := A.continuous_fieldDet
  have jac (i : Fin 3) : Tendsto (J ∘ (fun ε : ℝ => (ε,f i ε))) (𝓝 0) (𝓝 (J (0,v i))) := by
    have pair : Tendsto (fun ε : ℝ => (ε,f i ε)) (𝓝 0) (𝓝 ((0:ℝ),v i)) := tendsto_id.prodMk_nhds (limit i)
    exact (contJ.tendsto ((0:ℝ),v i)).comp pair
  have sep : leftVertex≠rightVertex := by
    intro eq
    have := congrFun eq 0
    norm_num [leftVertex,rightVertex] at this
  have apart := ((limit 1).sub (limit 2)).eventually_ne (sub_ne_zero.mpr (show v 1≠v 2 from sep))
  refine ⟨⟨K,compact,covers,f 0,f 1,f 2,⟨(origin 0).1,(origin 1).1,(origin 2).1⟩,
    ⟨(origin 0).2,(origin 1).2,(origin 2).2⟩,?_⟩⟩
  filter_upwards [exhaust,(jac 0) (lt_mem_nhds center),(jac 1) (gt_mem_nhds left.2),
    (jac 2) (gt_mem_nhds right.2),apart] with ε exactCount pos negL negR ne
  change 0<fieldDet (A.field ε) (f 0 ε) at pos
  change fieldDet (A.field ε) (f 1 ε)<0 at negL
  change fieldDet (A.field ε) (f 2 ε)<0 at negR
  have classified : equilibria (A.field ε) ∩ K={f 0 ε,f 1 ε,f 2 ε} := by
    rw [← range_three (fun i => f i ε),← exactCount]
    ext z
    exact and_comm
  have existsAt (i) : f i ε∈equilibria (A.field ε) := by
    have loc := exactCount.symm ▸ (mem_range_self (f:=fun j => f j ε) i)
    exact loc.2
  refine ⟨classified,pos,⟨existsAt 1,negL⟩,⟨existsAt 2,negR⟩,?_,?_,sub_ne_zero.mp ne⟩
  · intro eq
    exact negL.not_gt (eq ▸ pos)
  · intro eq
    exact negR.not_gt (eq ▸ pos)

/-- Compact part of the plane count: once the reference equilibria in a
compact outer bound are localized and the perturbed equilibria stay in
that bound, the three continued branches exhaust the whole plane. -/
theorem EquilibriumContinuation.global_of_confinement {A : Family} {p : Parameters} {c : Plane}
    (E : EquilibriumContinuation A p c) {L : Set Plane} (compact : IsCompact L)
    (reference : equilibria (A.field 0) ∩ L⊆interior E.K)
    (outer : ∀ᶠ ε in 𝓝[>] (0:ℝ), equilibria (A.field ε)⊆L) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), equilibria (A.field ε)={E.q ε,E.a ε,E.b ε} := by
  have within := compact_zeros_enter_open (F:=fun w : ℝ×Plane => fieldValue (A.field w.1) w.2)
    compact isOpen_interior A.smooth_field.continuous (fun z hz eq => reference ⟨eq,hz⟩)
  filter_upwards [outer,within.filter_mono nhdsWithin_le_nhds,E.nearby.filter_mono nhdsWithin_le_nhds] with ε bound near localE
  rw [← localE.count]
  exact (inter_eq_left.mpr (fun z hz => interior_subset (near z (bound hz) hz))).symm

end Waterdrop
