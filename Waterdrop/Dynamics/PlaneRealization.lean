module

public import Waterdrop.Dynamics.ExteriorEquilibria
public import Waterdrop.Lens.PlaneCriticalCount
public import Waterdrop.Dynamics.EquilibriumWitness

@[expose] public section

/-! The one maximizing plane-positive field has exactly the continued
inner equilibrium and both exterior saddles throughout its common
positive parameter interval. -/

noncomputable section
namespace Waterdrop
open Set Filter Function Hilbert16Target PlaneCurvature PlanarDynamics Lens Lens.ChordExtension
open scoped Topology

theorem Pencil.plane_global_witness (D : ℕ) (hD : 12≤D) :
    ∃ (p : Parameters) (c : Space) (F : Waterdrop.Family) (E : EquilibriumContinuation F p c),
      let bottom := bottomGraph p.m p.d p.α p.θ
      PeriodLens F bottom c ∧ SpeedPositive F .plane bottom ∧
      ∃ (d : ℚ) (e : Fin (Allocation.guarantee D .plane)→ℝ)
        (O : ℝ→Fin (Allocation.guarantee D .plane)→Set Space),
        0<d ∧ Injective e ∧
        (∀ i, e i∈Ioo 0 (atPoint F.H c) ∧ Tendsto (fun ε => Metric.hausdorffDist (O ε i) (energyOval F bottom (e i)))
          (𝓝[>] 0) (𝓝 0)) ∧ ∀ ε∈Ioo (0:ℝ) (d:ℝ),
          (∀ j, (F.field ε j).totalDegree=D) ∧ NestAt .plane D (F.field ε) (O ε) ∧
          (AnalyticAt ℝ E.q ε ∧ AnalyticAt ℝ E.a ε ∧ AnalyticAt ℝ E.b ε) ∧
          LocalEquilibria (F.field ε) E.K (E.q ε) (E.a ε) (E.b ε) ∧
          EquilibriaPlaced (F.field ε) (O ε) (E.q ε) (E.a ε) (E.b ε) ∧
          equilibria (F.field ε)={E.q ε,E.a ε,E.b ε} := by
  let Q := fun p : Parameters => ∃ c : Space, EnergyGeometry p c ∧ Even p.m ∧ p.d=p.m-1 ∧ p.α≤1 ∧
    ∀ A : Waterdrop.Family, A.H=p.H → (∀ w, 0<atPoint A.S w) → equilibria (A.field 0)={c,leftVertex,rightVertex}
  have select (m : ℕ) (hm : 2 ≤ m) (ev : Even m) (α : ℚ) (ha : 0<α) (cap : α<1) :
      ∃ T>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<T → Q ⟨m,((m:ℤ)+1-Region.plane.nu).toNat,α,θ⟩ := by
    have deg : ((m:ℤ)+1-Region.plane.nu).toNat=m-1 := by simp only [Region.nu]; omega
    rw [deg]
    obtain ⟨T,tp,geometry⟩ := plane_drift_three hm ev ha cap
    refine ⟨T,tp,?_⟩
    intro θ hp small
    obtain ⟨c,g,eq⟩ := geometry θ hp small
    exact ⟨c,g,ev,rfl,cap.le,eq⟩
  obtain ⟨p,ha,ht,⟨c,g,even,hd,cap,reference⟩,a,b,S,raw,positive,speed,v,inj,zeros⟩ :=
    Pencil.guarantee_graded_boundary_for_row .plane Q select D hD
  obtain ⟨_,_,_,scale⟩ := Pencil.exact_degree_from_boundary hD .plane g a b S raw positive speed v inj zeros
  obtain ⟨σ,_,_,_,_,B,_,correct⟩ := scale 1 zero_lt_one
  obtain ⟨L,K,compact,outer⟩ := raw.plane_exterior even hd ha cap ht.le σ
  obtain ⟨k,large,shift⟩ := correct L
  obtain ⟨s,t,_,_,plane,_,data,d₀,pos,degree⟩ := shift 1 zero_lt_one
  obtain ⟨rfl,rfl⟩ := plane rfl
  let F := (energyFamily p σ a b S).appendixFamily D p.m .plane k 0 0
  obtain ⟨W,R,_,_,_,e,_,levels,q,δ,branches,nest,degrees⟩ := CorrectedLevels.returns_on_brackets
    (F:=F) g data rfl pos degree
  obtain ⟨E⟩ := g.continue_equilibria F rfl data.speed.on_closure
  obtain ⟨d,dp,dd,placed⟩ := E.common_interval g R B branches nest
  have base := reference F rfl data.speed
  have triple : ({c,leftVertex,rightVertex}:Set Space)⊆interior E.K := by
    rw [← g.closed_critical]
    exact fun _ h => E.covers h.1
  have confined : ∀ᶠ ε in 𝓝[>] (0:ℝ), equilibria (F.field ε) ⊆ K :=
    Filter.Eventually.mono (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))
      (fun ε hp => outer k large ε hp)
  have total := E.global_of_confinement compact (fun z hz => triple (base ▸ hz.1)) confined
  obtain ⟨h,hp,small⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp total
  obtain ⟨η,ep,range⟩ := exists_rat_btwn (lt_min hp (show 0<(d:ℝ) by exact_mod_cast dp))
  refine ⟨p,c,F,E,data.periods,data.speed,η,e,(fun ε i => R.turnImage ε (q i ε)),by exact_mod_cast ep,
    levels.injective,fun i => ⟨levels.regular i,branches.limit i⟩,?_⟩
  intro ε he
  have inside : ε∈Ioo (0:ℝ) (d:ℝ) := ⟨he.1,he.2.trans (range.trans_le (min_le_right ..))⟩
  have interval : ε∈Ioo (0:ℝ) (δ:ℝ) := ⟨he.1,inside.2.trans (by exact_mod_cast dd)⟩
  obtain ⟨analyticAt,localE,placement⟩ := placed ε inside
  have all := small ⟨he.1,he.2.trans (range.trans_le (min_le_left ..))⟩
  refine ⟨(degrees ε interval).2.1,?_,analyticAt,localE,placement,all⟩
  exact ⟨branches.images ε interval,fun i => (branches.returns ε interval i).2.2.2.2,E.q ε,E.a ε,E.b ε,
    localE.center,localE.distinct.1,localE.distinct.2.1,localE.distinct.2.2,localE.left,localE.right,
    placement.1,placement.2,all⟩

theorem plane_realization (D : ℕ) (hD : 12≤D) : Realization D .plane := by
  obtain ⟨p,c,F,E,period,speed,d,e,O,dp,inj,lim,stable⟩ := Pencil.plane_global_witness D hD
  refine ⟨F,_,c,period,speed,(d:ℝ),e,O,by exact_mod_cast dp,inj,lim,?_⟩
  intro ε he
  obtain ⟨degrees,nest,_⟩ := stable ε he
  exact ⟨by rw [FieldDegree,degrees 0,degrees 1,max_self],nest⟩

end Waterdrop
