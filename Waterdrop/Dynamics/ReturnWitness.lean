module

public import Waterdrop.Dynamics.DegreeWitness
public import Waterdrop.Dynamics.CycleNesting

@[expose] public section

/-! First returns for the maximizing waterdrop row with the original
rational construction, corrected numerator, energy brackets, and exact
degree of the real field throughout the common perturbation interval. -/

noncomputable section
namespace Waterdrop
open Set Filter Function Hilbert16Target PlaneCurvature PlanarDynamics Lens Lens.ChordExtension
open scoped Topology ContDiff

/-- All the original closed brackets share one section. The uniform limits
use the canonical energy return, and the fixed labels track actual cycles
up to the common rational endpoint. -/
def ReturnsOnBrackets {ι : Type*} {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (D : ℕ) (r : Region) (F : Waterdrop.Family) {f : ℝ→ℝ} {e : ι→ℝ}
    (B : SignedBrackets f 0 (atPoint p.H c) e) : Prop :=
  let K := Pencil.bracketInputs B
  ∃ (W : EnergyWindow (atPoint p.H c)) (R : SectionReturns g F W), K⊆R.energies ∧
    TendstoUniformlyOn (fun ε h => (g.energyReturn F W ε h-h)/ε) (orbitVariation F p c) (𝓝[>] 0) K ∧
    TendstoUniformlyOn (fun ε => deriv (fun h => (g.energyReturn F W ε h-h)/ε))
      (deriv (orbitVariation F p c)) (𝓝[>] 0) K ∧
    ∃ z : ι→ℝ, (∀ i, z i∈Ioo (B.left i) (B.right i)) ∧ VariationLevels F p c z ∧
      ∃ (q : ι→ℝ→ℝ) (δ : ℚ), R.CycleBranches z B.left B.right q δ ∧
        (∀ ε∈Ioo (0:ℝ) (δ:ℝ), OneNest c (fun i => R.turnImage ε (q i ε))) ∧ ∀ ε∈Ioo (0:ℝ) (δ:ℝ),
        FieldDegree (F.field ε)=D ∧ (∀ j, (F.field ε j).totalDegree=D) ∧
          (r=.closedLens → IsRelPrime (F.complexField ε 0) (F.complexField ε 1))

theorem CorrectedLevels.returns_on_brackets {ι : Type*} [Finite ι] {p : Parameters} {c : Space}
    (g : EnergyGeometry p c) {D : ℕ} {r : Region} {A F : Waterdrop.Family}
    {e : ι→ℝ} {B : SignedBrackets (orbitVariation A p c) 0 (atPoint p.H c) e}
    (data : CorrectedLevels r p c A F B) (energy : F.H=p.H) {d : ℚ} (dp : 0<d)
    (degrees : ∀ ε∈Ioo (0:ℝ) (d:ℝ), FieldDegree (F.field ε)=D ∧ (∀ j, (F.field ε j).totalDegree=D) ∧
      (r=.closedLens → IsRelPrime (F.complexField ε 0) (F.complexField ε 1))) : ReturnsOnBrackets g D r F B := by
  let K := Pencil.bracketInputs B
  have compact : IsCompact K := Pencil.bracketInputs_compact B
  have regular : K⊆Ioo 0 (atPoint p.H c) := by
    intro h hh
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    exact ⟨(B.endpoints i).1.trans_le hi.1,hi.2.trans_lt (B.endpoints i).2.2.2⟩
  have speed (z : Space) (hz : z∈lensSet (bottomGraph p.m p.d p.α p.θ)) :=
    data.speed.on_closure z (subset_closure hz)
  obtain ⟨W,R,cover⟩ := g.compact_first_returns F energy speed compact regular
  have inside : K⊆R.energies := fun h hh => cover h hh
  obtain ⟨values,slopes⟩ := R.uniform_first_variation energy compact inside
  obtain ⟨z,locations,levels⟩ := data.roots
  have included (i) : z i∈R.energies := inside (mem_iUnion.mpr ⟨i,Ioo_subset_Icc_self (locations i)⟩)
  obtain ⟨q,δ,small,branches⟩ := R.hyperbolic_branches energy speed levels.injective included locations levels.zeros
    (show 0<(d:ℝ) by exact_mod_cast dp)
  refine ⟨W,R,inside,values,slopes,z,locations,levels,q,δ,branches,?_,fun ε he => degrees ε ⟨he.1,he.2.trans small⟩⟩
  intro ε he
  exact SectionReturns.CycleBranches.oneNest R branches
    (fun i h hh => inside (Set.mem_iUnion.mpr ⟨i,Ioo_subset_Icc_self hh⟩)) B.disjoint he

/-- Same rational choices as the degree and corrected-variation construction,
now with genuine nearby first returns and all the allocated hyperbolic cycles. -/
theorem Pencil.guarantee_return_witness (D : ℕ) (hD : 12≤D) (r : Region) :
    ∃ p : Parameters, 0<p.α ∧ 0<p.θ ∧ ∃ (c : Space) (g : EnergyGeometry p c),
      ∃ a b S : ChordExtension.Family, Pencil.RawDegrees D r p a b S ∧
      ∃ v : Fin (Allocation.guarantee D r)→ℝ, Injective v ∧
        (∀ i, v i∈Ioo 0 (1/2:ℝ) ∧ Pencil.boundaryRead p a b S (v i)=0 ∧ deriv (Pencil.boundaryRead p a b S) (v i)≠0) ∧
        (∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S) ∧
        let Φ := energyIntegral p c a b S
        ∃ l>0, ∃ T : SignedBrackets (fun u => Φ (0,u)) l (1/2:ℝ) v, ∀ cap>0,
          ∃ σ : ℚ, 0<σ ∧ (σ:ℝ)<cap ∧
            let A := energyFamily p σ a b S
            ∃ e : Fin (Allocation.guarantee D r)→ℝ, VariationLevels A p c e ∧
              ∃ B : SignedBrackets (orbitVariation A p c) 0 (atPoint p.H c) e,
                (∀ i h, h∈Icc (B.left i) (B.right i) → h/(σ:ℝ)∈Ioo (T.left i) (T.right i)) ∧
                ∀ L : ℚ, ∃ k>max 0 L, ∀ η>0, ∃ s t : ℚ, |(s:ℝ)|<η ∧ |(t:ℝ)|<η ∧
                  (r=.plane → s=0 ∧ t=0) ∧ (r=.closedLens → 0<s ∧ 0<t) ∧
                  let F := A.appendixFamily D p.m r k s t
                  CorrectedLevels r p c A F B ∧ ReturnsOnBrackets g D r F B := by
  obtain ⟨p,ha,ht,c,g,a,b,S,raw,v,inj,zeros,positive,l,lp,T,scale⟩ := Pencil.guarantee_exact_degree_witness D hD r
  refine ⟨p,ha,ht,c,g,a,b,S,raw,v,inj,zeros,positive,l,lp,T,?_⟩
  intro cap cp
  obtain ⟨σ,sp,small,e,levels,B,loc,correct⟩ := scale cap cp
  refine ⟨σ,sp,small,e,levels,B,loc,?_⟩
  intro L
  obtain ⟨k,large,shift⟩ := correct L
  refine ⟨k,large,?_⟩
  intro η ηp
  obtain ⟨s,t,sh,th,plane,closed,data,d,dp,degrees⟩ := shift η ηp
  exact ⟨s,t,sh,th,plane,closed,data,data.returns_on_brackets g rfl dp degrees⟩

/-- The dynamical part of the all-degree conclusion through hyperbolicity
and Hausdorff convergence. The energy labels carry the unperturbed nest. -/
theorem Pencil.guarantee_hyperbolic_cycles (D : ℕ) (hD : 12≤D) (r : Region) :
    ∃ (F : Waterdrop.Family) (bottom : ℝ→ℝ) (c : Space), PeriodLens F bottom c ∧ SpeedPositive F r bottom ∧
      ∃ (δ : ℚ) (e : Fin (Allocation.guarantee D r)→ℝ) (cycle : ℝ→Fin (Allocation.guarantee D r)→Set Space),
        0<δ ∧ Injective e ∧ OneNest c (fun i => energyOval F bottom (e i)) ∧
        (∀ i, e i∈Ioo 0 (atPoint F.H c) ∧
          Tendsto (fun ε => Metric.hausdorffDist (cycle ε i) (energyOval F bottom (e i))) (𝓝[>] 0) (𝓝 0)) ∧
        ∀ ε∈Ioo (0:ℝ) (δ:ℝ), FieldDegree (F.field ε)=D ∧ OneNest c (cycle ε) ∧ Injective (cycle ε) ∧
          ∀ i, HyperbolicReturn (F.field ε) (cycle ε i) ∧ HyperbolicLimitCycle (F.field ε) (cycle ε i) := by
  obtain ⟨p,_,_,c,g,a,b,S,_,_,_,_,_,_,_,_,scale⟩ := Pencil.guarantee_return_witness D hD r
  obtain ⟨σ,_,_,_,_,B,_,correct⟩ := scale 1 zero_lt_one
  obtain ⟨k,_,shift⟩ := correct 0
  obtain ⟨s,t,_,_,_,_,data,_,R,_,_,_,e,_,levels,q,δ,branches,nested,degrees⟩ := shift 1 zero_lt_one
  let F := (energyFamily p σ a b S).appendixFamily D p.m r k s t
  refine ⟨F,_,c,data.periods,data.speed,δ,e,(fun ε i => R.turnImage ε (q i ε)),branches.threshold.1,
    levels.injective,levels.nested,fun i => ⟨levels.regular i,branches.limit i⟩,?_⟩
  intro ε he
  refine ⟨(degrees ε he).1,nested ε he,branches.images ε he,fun i => ?_⟩
  have ret := (branches.returns ε he i).2.2.2.2
  exact ⟨ret,ret.limitCycle⟩

end Waterdrop
