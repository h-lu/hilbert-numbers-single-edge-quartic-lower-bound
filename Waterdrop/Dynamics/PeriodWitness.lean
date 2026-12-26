module

public import Waterdrop.Dynamics.OvalIntegral

@[expose] public section

/-! The common rational witness for the boundary zeros and the actual
unperturbed period annulus. Energy-label observables are computed along the
same trajectories that realize the signed first return. -/

noncomputable section
namespace Waterdrop
open Set Function Hilbert16Target PlanarDynamics QuarticCompanion PlaneCurvature Lens Lens.ChordExtension
open scoped ContDiff

namespace Lens

/-- On one short section of the matched polynomial field, one family of paths
witnesses all four assertions, including the integral on the physical time interval. -/
structure WindowFlights {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (σ : ℚ) (a b S : ChordExtension.Family) (W : EnergyWindow (atPoint p.H c)) (γ : ℝ→ℝ→Space) : Prop where
  signed : IsSignedReturn ((energyFamily p σ a b S).field 0) (g.signedSection W) W.labels γ
    (fun s => turnTime (energyFamily p σ a b S) p c (W.middle+s))
  labels : ∀ s∈W.labels,
    let A := energyFamily p σ a b S
    let h := W.middle+s
    let T := turnTime A p c h
    let cut := g.signedSection W
    cut.coordinate (γ s T)=s ∧
      SectionOrbit (A.field 0) (energyOval A (bottomGraph p.m p.d p.α p.θ) h) cut.image (sectionPoint W s) T (γ s) ∧
      RegularReferenceSolution (fun ε => fieldValue (A.field ε)) (sectionPoint W) cut.image (sectionHeight c) 0 s T (γ s) ∧
      (∫ t in 0..T, atPoint A.ratePoly (γ s t))=ovalIntegral p c a b S h (h/(σ:ℝ))

theorem EnergyGeometry.window_flights {p : Parameters} {c : Space} (g : EnergyGeometry p c) (σ : ℚ)
    (a b S : ChordExtension.Family)
    (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint (atEnergy p σ S) z)
    (W : EnergyWindow (atPoint p.H c)) : WindowFlights g σ a b S W (sectionFlow (energyFamily p σ a b S) W) := by
  let A := energyFamily p σ a b S
  obtain ⟨signed,valid⟩ := g.unperturbed_signed_return A rfl speed W
  refine ⟨signed,?_⟩
  intro s hs
  obtain ⟨coordinate,flight,ref,integral⟩ := valid s hs
  refine ⟨coordinate,flight,ref,(integral (atPoint A.ratePoly) (smooth_atPoint _).continuous.continuousOn).trans ?_⟩
  exact intervalIntegral.integral_congr (fun t _ => physical_density g σ a b S speed (W.regular hs) t)

/-- On a level selected by a boundary label, the time integral is exactly the
positive-energy functional at that same label. This equality supplies its value
without imposing a zero on the positive-energy level. -/
theorem EnergyGeometry.scaled_physical_flight {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    {σ : ℚ} (sp : 0<σ) (a b S : ChordExtension.Family)
    (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint (atEnergy p σ S) z)
    {v : ℝ} (loc : v∈Ioo 0 (1/2:ℝ)) (small : (σ:ℝ)<2*atPoint p.H c) :
    let A := energyFamily p σ a b S
    let h := (σ:ℝ)*v
    let T := turnTime A p c h
    let O := energyOval A (bottomGraph p.m p.d p.α p.θ) h
    let γ := solutionValue (fieldValue (A.field 0)) (levelPath p c h 0)
    SectionOrbit (A.field 0) O (PolarBoundary.sectionRay c) (levelPath p c h 0) T γ ∧
      (∫ t in 0..T, atPoint A.ratePoly (γ t))=energyIntegral p c a b S (h,v) := by
  intro A h T O actual
  have pos : 0<(σ:ℝ) := by exact_mod_cast sp
  have hh : h∈Ioo 0 (atPoint p.H c) := ⟨mul_pos pos loc.1,by
    dsimp [h]
    linarith only [mul_lt_mul_of_pos_left loc.2 pos,small]⟩
  obtain ⟨γ,flight,integral⟩ := g.oval_flight A rfl speed hh
  rw [show actual=γ from flight.canonical]
  refine ⟨flight,(integral (atPoint A.ratePoly) (smooth_atPoint _).continuous.continuousOn).trans ?_⟩
  rw [energyIntegral_regular p c a b S hh.1,← show h/(σ:ℝ)=v by dsimp [h]; field_simp]
  exact intervalIntegral.integral_congr (fun t _ => physical_density g σ a b S speed hh t)

end Lens

/-- Both positivity classes at every requested degree, with the very same
deformation, coefficients and boundary labels as the geometric construction.
Actual unperturbed orbits exist throughout the annulus. The simple-zero
assertion in this theorem belongs to the boundary function. -/
theorem Pencil.guarantee_period_witness (D : ℕ) (hD : 12≤D) (r : Region) :
    ∃ p : Lens.Parameters, 0<p.α ∧ 0<p.θ ∧ ∃ c : Space, ∃ g : EnergyGeometry p c,
      ∃ a b S : ChordExtension.Family, ∃ v : Fin (Allocation.guarantee D r) → ℝ, Injective v ∧
        (∀ i, v i∈Ioo 0 (1/2:ℝ) ∧ Pencil.boundaryRead p a b S (v i)=0 ∧ deriv (Pencil.boundaryRead p a b S) (v i)≠0) ∧
        (∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S) ∧
        ContDiffOn ℝ ∞ (energyIntegral p c a b S) (Ioo 0 (atPoint p.H c) ×ˢ (univ : Set ℝ)) ∧
        ∀ σ : ℚ, 0<σ →
          let A := energyFamily p σ a b S
          let bottom := bottomGraph p.m p.d p.α p.θ
          SpeedPositive A r bottom ∧ PeriodLens A bottom c ∧
          Saddle (A.field 0) leftVertex ∧ Saddle (A.field 0) rightVertex ∧
          (∃ K : Set Space, IsCompact K ∧ closure (lensSet bottom)⊆interior K ∧
            (∀ z∈K, 0<atPoint A.S z) ∧ equilibria (A.field 0) ∩ K={c,leftVertex,rightVertex}) ∧
          (∀ W : EnergyWindow (atPoint p.H c), WindowFlights g σ a b S W (sectionFlow A W)) ∧
          ((σ:ℝ)<2*atPoint p.H c →
            let h := fun i => (σ:ℝ)*v i
            let O := fun i => energyOval A bottom (h i)
            OneNest c O ∧ ∀ i,
              let γ := solutionValue (fieldValue (A.field 0)) (levelPath p c (h i) 0)
              SectionOrbit (A.field 0) (O i) (PolarBoundary.sectionRay c) (levelPath p c (h i) 0) (turnTime A p c (h i)) γ ∧
              (∫ t in 0..turnTime A p c (h i), atPoint A.ratePoly (γ t))=energyIntegral p c a b S (h i,v i)) := by
  obtain ⟨p,ha,ht,⟨c,g⟩,a,b,S,independent,family,v,inj,zeros⟩ := Pencil.guarantee_independent_boundary_witness_with
    (fun p => ∃ c, EnergyGeometry p c) (fun _ hm d _ ha cap => energy_geometry hm d ha cap) D hD r
  refine ⟨p,ha,ht,c,g,a,b,S,v,inj,zeros,independent,smooth_energyIntegral g a b S independent,?_⟩
  intro σ pos A bottom
  have speed := family σ pos
  obtain ⟨left,right,neighborhood⟩ := g.field_neighborhood A rfl speed.on_closure
  have interiorSpeed : ∀ z∈lensSet bottom, 0<atPoint A.S z := fun z hz => speed.on_closure z (subset_closure hz)
  exact ⟨speed,g.periodLens A rfl interiorSpeed,left,right,neighborhood,g.window_flights σ a b S interiorSpeed,
    fun small => ⟨(g.scaled_nest A rfl interiorSpeed inj (fun i => (zeros i).1) (by exact_mod_cast pos) small).1,
      fun i => g.scaled_physical_flight pos a b S interiorSpeed (zeros i).1 small⟩⟩

end Waterdrop
