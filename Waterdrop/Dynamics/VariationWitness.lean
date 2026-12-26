module

public import Waterdrop.Dynamics.PositiveVariation

@[expose] public section

/-! Positive-energy first-variation zeros for the common rational waterdrop
selection and both speed regions, before the corrections of Appendix E. -/

noncomputable section
namespace Waterdrop
open Set Filter Function Hilbert16Target PlanarDynamics QuarticCompanion PlaneCurvature Lens Lens.ChordExtension
open scoped ContDiff Topology

/-- Each regular energy carries the canonical trajectory from its section
point. The time integral is zero there, with nonzero ordinary energy
derivative. Its signed energy brackets have a common positive margin. -/
structure VariationLevels {ι : Type*} (A : Waterdrop.Family) (p : Lens.Parameters) (c : Space) (e : ι→ℝ) : Prop where
  injective : Injective e
  regular : ∀ i, e i∈Ioo 0 (atPoint p.H c)
  nested : OneNest c (fun i => energyOval A (bottomGraph p.m p.d p.α p.θ) (e i))
  flight : ∀ i, let start := levelPath p c (e i) 0
    SectionOrbit (A.field 0) (energyOval A (bottomGraph p.m p.d p.α p.θ) (e i))
      (PolarBoundary.sectionRay c) start (turnTime A p c (e i)) (solutionValue (fieldValue (A.field 0)) start)
  zeros : ∀ i, orbitVariation A p c (e i)=0 ∧ deriv (orbitVariation A p c) (e i)≠0
  brackets : Nonempty (SignedBrackets (orbitVariation A p c) 0 (atPoint p.H c) e)

/-- The physical flight identity holds on an open energy interval, hence
also identifies the ordinary energy derivative at a selected diagonal zero. -/
theorem Lens.EnergyGeometry.simple_variation_of_diagonal {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (a b S : ChordExtension.Family) (σ : ℚ) (h : ℝ)
    (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint (energyFamily p σ a b S).S z)
    (regular : h∈Ioo 0 (atPoint p.H c))
    (hit : energyIntegral p c a b S (h,h/(σ:ℝ))=0 ∧ deriv (fun u => energyIntegral p c a b S (u,u/(σ:ℝ))) h≠0) :
    orbitVariation (energyFamily p σ a b S) p c h=0 ∧ deriv (orbitVariation (energyFamily p σ a b S) p c) h≠0 := by
  have near : orbitVariation (energyFamily p σ a b S) p c =ᶠ[𝓝 h] (fun u => energyIntegral p c a b S (u,u/(σ:ℝ))) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds regular) (fun _ hh => (g.variation_flight σ a b S speed hh).2)
  exact ⟨near.eq_of_nhds.trans hit.1,near.deriv_eq ▸ hit.2⟩

/-- Every degree and either positivity class have the full allocated number
of distinct simple zeros of the actual unperturbed orbit integral for the
matched numerator. One positive rational scale below any given cap works
for all brackets with the same deformation and coefficients. -/
theorem Pencil.guarantee_variation_witness (D : ℕ) (hD : 12≤D) (r : Region) :
    ∃ p : Lens.Parameters, 0<p.α ∧ 0<p.θ ∧ ∃ c : Space, ∃ g : EnergyGeometry p c,
      ∃ a b S : ChordExtension.Family, ∃ v : Fin (Allocation.guarantee D r)→ℝ, Injective v ∧
        (∀ i, v i∈Ioo 0 (1/2:ℝ) ∧ Pencil.boundaryRead p a b S (v i)=0 ∧ deriv (Pencil.boundaryRead p a b S) (v i)≠0) ∧
        (∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S) ∧
        let Φ := energyIntegral p c a b S
        ∃ l>0, ∃ B : SignedBrackets (fun t => Φ (0,t)) l (1/2:ℝ) v, ∀ cap>0,
          ∃ σ : ℚ, 0<σ ∧ (σ:ℝ)<cap ∧
            (∀ t∈Icc l (1/2:ℝ), (σ:ℝ)*t∈Ioo 0 (atPoint p.H c) ∧
              |Φ ((σ:ℝ)*t,t)-Φ (0,t)|<B.margin/2 ∧
              |deriv (fun x => Φ ((σ:ℝ)*x,x)) t-deriv (fun x => Φ (0,x)) t|<B.margin/2) ∧
            let A := energyFamily p σ a b S
            let bottom := bottomGraph p.m p.d p.α p.θ
            SpeedPositive A r bottom ∧ PeriodLens A bottom c ∧
              Saddle (A.field 0) leftVertex ∧ Saddle (A.field 0) rightVertex ∧
              (∃ K : Set Space, IsCompact K ∧ closure (lensSet bottom)⊆interior K ∧
                (∀ z∈K, 0<atPoint A.S z) ∧ equilibria (A.field 0) ∩ K={c,leftVertex,rightVertex}) ∧
              (∀ W : EnergyWindow (atPoint p.H c), WindowFlights g σ a b S W (sectionFlow A W)) ∧
              ∃ e : Fin (Allocation.guarantee D r)→ℝ, (∀ i, e i/(σ:ℝ)∈Ioo (B.left i) (B.right i)) ∧
                VariationLevels A p c e := by
  obtain ⟨p,ha,ht,c,g,a,b,S,v,inj,zeros,independent,_,field⟩ := Pencil.guarantee_period_witness D hD r
  obtain ⟨l,lp,B,lift⟩ := g.diagonal_zeros a b S independent inj zeros
  refine ⟨p,ha,ht,c,g,a,b,S,v,inj,zeros,independent,l,lp,B,?_⟩
  intro cap capPos
  obtain ⟨σ,sp,small,window,e,ei,hits⟩ := lift cap capPos
  obtain ⟨speed,period,left,right,neighborhood,flights,_⟩ := field σ sp
  let A := energyFamily p σ a b S
  have positive (z : Space) (hz : z∈lensSet (bottomGraph p.m p.d p.α p.θ)) : 0<atPoint A.S z :=
    speed.on_closure z (subset_closure hz)
  have regular := fun i => (hits i).1
  have simple (i) := g.simple_variation_of_diagonal a b S σ (e i) positive (regular i) (hits i).2.2
  have physical := signedBrackets_of_simple_zeros ((g.smooth_variation σ a b S independent positive).of_le (by simp))
    e ei regular (fun i => (simple i).1) (fun i => (simple i).2)
  exact ⟨σ,sp,small,window,speed,period,left,right,neighborhood,flights,e,fun i => (hits i).2.1,
    ei,regular,g.oneNest A rfl e ei regular,fun i => (g.variation_flight σ a b S positive (regular i)).1,
    simple,physical⟩

end Waterdrop
