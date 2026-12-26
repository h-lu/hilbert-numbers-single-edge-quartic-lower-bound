module

public import Waterdrop.Dynamics.EquilibriumPlacement
public import Waterdrop.Dynamics.EquilibriumCount
public import Waterdrop.Dynamics.ReturnWitness

@[expose] public section

/-! Simultaneous equilibrium placement and the closed-lens count for
the maximizing polynomial family, with one positive rational endpoint. -/

noncomputable section
namespace Waterdrop
open Set Filter Function Hilbert16Target PlaneCurvature PlanarDynamics Lens
open scoped Topology

theorem EquilibriumContinuation.common_interval {ι : Type*} [Finite ι] {p : Parameters} {c : Plane}
    {A : Family} (E : EquilibriumContinuation A p c) (g : EnergyGeometry p c)
    {W : EnergyWindow (atPoint p.H c)} (R : SectionReturns g A W) {f : ℝ→ℝ} {input z : ι→ℝ}
    (B : SignedBrackets f 0 (atPoint p.H c) input) {q : ι→ℝ→ℝ} {δ : ℚ}
    (branches : R.CycleBranches z B.left B.right q δ)
    (nest : ∀ ε∈Ioo (0:ℝ) (δ:ℝ), OneNest c (fun i => R.turnImage ε (q i ε))) :
    ∃ d : ℚ, 0<d ∧ d<δ ∧ ∀ ε∈Ioo (0:ℝ) (d:ℝ),
      (AnalyticAt ℝ E.q ε ∧ AnalyticAt ℝ E.a ε ∧ AnalyticAt ℝ E.b ε) ∧
      LocalEquilibria (A.field ε) E.K (E.q ε) (E.a ε) (E.b ε) ∧
      EquilibriaPlaced (A.field ε) (fun i => R.turnImage ε (q i ε)) (E.q ε) (E.a ε) (E.b ε) := by
  obtain ⟨h,hp,keep⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    ((E.analytic_near.filter_mono nhdsWithin_le_nhds).and (E.place_cycles g R B branches nest))
  have dp : 0<(δ:ℝ) := by exact_mod_cast branches.threshold.1
  obtain ⟨d,pos,small⟩ := exists_rat_btwn (lt_min hp dp)
  obtain ⟨dh,dδ⟩ := lt_min_iff.mp small
  exact ⟨d,by exact_mod_cast pos,by exact_mod_cast dδ,fun ε he => keep ⟨he.1,he.2.trans dh⟩⟩

theorem Pencil.guarantee_equilibrium_witness (D : ℕ) (hD : 12≤D) (r : Region) :
    ∃ (p : Parameters) (c : Plane) (F : Family) (E : EquilibriumContinuation F p c),
      let bottom := bottomGraph p.m p.d p.α p.θ
      PeriodLens F bottom c ∧ SpeedPositive F r bottom ∧
      ∃ (d : ℚ) (e : Fin (Allocation.guarantee D r)→ℝ) (cycle : ℝ→Fin (Allocation.guarantee D r)→Set Plane),
        0<d ∧ Injective e ∧ OneNest c (fun i => energyOval F bottom (e i)) ∧
        (∀ i, e i∈Ioo 0 (atPoint F.H c) ∧
          Tendsto (fun ε => Metric.hausdorffDist (cycle ε i) (energyOval F bottom (e i))) (𝓝[>] 0) (𝓝 0)) ∧
        ∀ ε∈Ioo (0:ℝ) (d:ℝ), FieldDegree (F.field ε)=D ∧ (∀ j, (F.field ε j).totalDegree=D) ∧
          Injective (cycle ε) ∧ (∀ i, HyperbolicReturn (F.field ε) (cycle ε i) ∧ HyperbolicLimitCycle (F.field ε) (cycle ε i)) ∧
          (AnalyticAt ℝ E.q ε ∧ AnalyticAt ℝ E.a ε ∧ AnalyticAt ℝ E.b ε) ∧
          LocalEquilibria (F.field ε) E.K (E.q ε) (E.a ε) (E.b ε) ∧
          EquilibriaPlaced (F.field ε) (cycle ε) (E.q ε) (E.a ε) (E.b ε) ∧
          (r=.closedLens → (equilibria (F.field ε)).Finite ∧ 3≤(equilibria (F.field ε)).ncard ∧
            (equilibria (F.field ε)).ncard≤D^2) := by
  obtain ⟨p,_,_,c,g,a,b,S,_,_,_,_,_,_,_,_,scale⟩ := Pencil.guarantee_return_witness D hD r
  obtain ⟨σ,_,_,_,_,B,_,correct⟩ := scale 1 zero_lt_one
  obtain ⟨k,_,shift⟩ := correct 0
  obtain ⟨s,t,_,_,_,_,data,_,R,_,_,_,e,_,levels,q,δ,branches,nest,degrees⟩ := shift 1 zero_lt_one
  let F := (ChordExtension.energyFamily p σ a b S).appendixFamily D p.m r k s t
  obtain ⟨E⟩ := g.continue_equilibria F rfl data.speed.on_closure
  obtain ⟨d,dp,dd,place⟩ := E.common_interval g R B branches nest
  refine ⟨p,c,F,E,data.periods,data.speed,d,e,(fun ε i => R.turnImage ε (q i ε)),dp,levels.injective,levels.nested,
    fun i => ⟨levels.regular i,branches.limit i⟩,?_⟩
  intro ε he
  have interval : ε∈Ioo (0:ℝ) (δ:ℝ) := ⟨he.1,he.2.trans (by exact_mod_cast dd)⟩
  obtain ⟨degree,components,rel⟩ := degrees ε interval
  obtain ⟨regular,localE,placed⟩ := place ε he
  refine ⟨degree,components,branches.images ε interval,?_,regular,localE,placed,?_⟩
  · intro i
    have ret := (branches.returns ε interval i).2.2.2.2
    exact ⟨ret,ret.limitCycle⟩
  · intro closed
    obtain ⟨finite,bound⟩ := F.equilibria_bezout (rel closed)
    have comp (j : Fin 2) : (F.field ε j).totalDegree=D := components j
    rw [comp 0,comp 1,← pow_two] at bound
    exact ⟨finite,localE.three_le_ncard finite,bound⟩

/-- All quantifiers in the closed-lens realization of Theorem 1.1. -/
theorem closedLens_realization (D : ℕ) (hD : 12≤D) : Realization D .closedLens := by
  obtain ⟨p,c,F,E,period,speed,d,e,cycle,dp,inj,_,limits,all⟩ := Pencil.guarantee_equilibrium_witness D hD .closedLens
  refine ⟨F,_,c,period,speed,(d:ℝ),e,cycle,by exact_mod_cast dp,inj,limits,?_⟩
  intro ε he
  obtain ⟨degree,_,labels,cycles,_,eqs,placed,count⟩ := all ε he
  exact ⟨degree,labels,fun i => (cycles i).1,E.q ε,E.a ε,E.b ε,eqs.center,eqs.distinct.1,eqs.distinct.2.1,
    eqs.distinct.2.2,eqs.left,eqs.right,placed.1,placed.2,count rfl⟩

end Waterdrop
