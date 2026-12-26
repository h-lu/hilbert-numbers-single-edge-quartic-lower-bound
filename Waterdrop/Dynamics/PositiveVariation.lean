module

public import Waterdrop.Dynamics.StokesEstimates
public import Waterdrop.Dynamics.PeriodWitness
public import Waterdrop.Lens.PositiveEnergy

@[expose] public section

/-! A common rational energy scale for all boundary brackets. The lifted
zeros belong to the time integral along the canonical unperturbed orbit of
the matched field, with ordinary energy derivative nonzero. -/

noncomputable section
namespace Waterdrop.Lens
open Set Filter Function Hilbert16Target PlanarDynamics QuarticCompanion PlaneCurvature ChordExtension
open scoped ContDiff Topology

/-- First-variation integral for the specified numerator of the family,
with both trajectory and least period evaluated in physical time. -/
def orbitVariation (A : Waterdrop.Family) (p : Parameters) (c : Space) (h : ℝ) :=
  ∫ t in 0..turnTime A p c h, atPoint A.ratePoly
    (solutionValue (fieldValue (A.field 0)) (levelPath p c h 0) t)

theorem EnergyGeometry.variation_flight {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (σ : ℚ) (a b S : ChordExtension.Family)
    (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint (atEnergy p σ S) z)
    {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) :
    let A := energyFamily p σ a b S
    let start := levelPath p c h 0
    SectionOrbit (A.field 0) (energyOval A (bottomGraph p.m p.d p.α p.θ) h) (PolarBoundary.sectionRay c)
      start (turnTime A p c h) (solutionValue (fieldValue (A.field 0)) start) ∧
      orbitVariation A p c h=energyIntegral p c a b S (h,h/(σ:ℝ)) := by
  intro A start
  obtain ⟨γ,flight,integral⟩ := g.oval_flight A rfl speed hh
  refine ⟨?_,?_⟩
  · rwa [show solutionValue (fieldValue (A.field 0)) start=γ from flight.canonical]
  · unfold orbitVariation
    rw [flight.canonical,energyIntegral_regular p c a b S hh.1]
    exact (integral (atPoint A.ratePoly) (smooth_atPoint _).continuous.continuousOn).trans
      (intervalIntegral.integral_congr (fun t _ => physical_density g σ a b S speed hh t))

/-- Smoothness of the integral along the canonical trajectory, including
the dependence of its physical period and starting point on the energy. -/
theorem EnergyGeometry.smooth_variation {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (σ : ℚ) (a b S : ChordExtension.Family) {r : Region}
    (positive : ∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S)
    (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint (atEnergy p σ S) z) :
    ContDiffOn ℝ ∞ (orbitVariation (energyFamily p σ a b S) p c) (Ioo 0 (atPoint p.H c)) := by
  have arg : ContDiff ℝ ∞ (fun h : ℝ => (h,h/(σ:ℝ))) := by fun_prop
  exact ((smooth_energyIntegral g a b S positive).comp arg.contDiffOn (fun _ hh => ⟨hh,mem_univ _⟩)).congr
    (fun _ hh => (g.variation_flight σ a b S speed hh).2)

/-- All boundary labels receive disjoint brackets at positive distance from
zero. One arbitrarily small positive rational scale simultaneously controls
the diagonal C¹ error and lifts one distinct simple zero per bracket. -/
theorem EnergyGeometry.diagonal_zeros {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (a b S : ChordExtension.Family) {r : Region}
    (positive : ∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S)
    {ι : Type*} [Finite ι] {v : ι→ℝ} (inj : Injective v)
    (zeros : ∀ i, v i∈Ioo 0 (1/2:ℝ) ∧ Pencil.boundaryRead p a b S (v i)=0 ∧ deriv (Pencil.boundaryRead p a b S) (v i)≠0) :
    let Φ := energyIntegral p c a b S
    ∃ l>0, ∃ B : SignedBrackets (fun t => Φ (0,t)) l (1/2:ℝ) v, ∀ cap>0,
      ∃ σ : ℚ, 0<σ ∧ (σ:ℝ)<cap ∧
        (∀ t∈Icc l (1/2:ℝ), (σ:ℝ)*t∈Ioo 0 (atPoint p.H c) ∧
          |Φ ((σ:ℝ)*t,t)-Φ (0,t)|<B.margin/2 ∧
          |deriv (fun x => Φ ((σ:ℝ)*x,x)) t-deriv (fun x => Φ (0,x)) t|<B.margin/2) ∧
        ∃ e : ι→ℝ, Injective e ∧ ∀ i, e i∈Ioo 0 (atPoint p.H c) ∧
          e i/(σ:ℝ)∈Ioo (B.left i) (B.right i) ∧ Φ (e i,e i/(σ:ℝ))=0 ∧
          deriv (fun h => Φ (h,h/(σ:ℝ))) (e i)≠0 := by
  intro Φ
  have low : ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ i, l<v i := eventually_all.mpr fun i =>
    (gt_mem_nhds (zeros i).1.1).filter_mono nhdsWithin_le_nhds
  have posNear : ∀ᶠ l in 𝓝[>] (0:ℝ), 0<l := self_mem_nhdsWithin
  obtain ⟨l,lp,lv,lh⟩ := (posNear.and
    (low.and ((gt_mem_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds))).exists
  have same : (fun t => Φ (0,t))=Pencil.boundaryRead p a b S := funext (energyIntegral_zero p c a b S)
  obtain ⟨B⟩ := signedBrackets_of_simple_zeros (a := l) (b := 1/2)
    (f := fun t => Φ (0,t)) (same.symm ▸ (boundary_C1 g a b S positive).contDiffOn) v inj
    (fun i => ⟨lv i,(zeros i).1.2⟩) (fun i => (energyIntegral_zero p c a b S (v i)).trans (zeros i).2.1)
    (fun i => same.symm ▸ (zeros i).2.2)
  refine ⟨l,lp,B,?_⟩
  obtain ⟨d,dp,bound,C,cp,stokes⟩ := uniform_stokes g a b S positive (T := Icc l (1/2:ℝ)) isCompact_Icc
  intro cap capPos
  let small := min d (cap/2)
  have sp : 0<small := lt_min dp (half_pos capPos)
  have le : small≤atPoint p.H c := (min_le_left ..).trans bound
  obtain ⟨σ,spos,window,e,ei,hits⟩ := positive_energy_zeros_with_window lp lh.le Subset.rfl cp sp Φ B
    (fun i _ hx => ⟨(B.endpoints i).1.le.trans hx.1,hx.2.trans (B.endpoints i).2.2.2.le⟩)
    (fun t ht h hh => by
      obtain ⟨dif,val,input,energy⟩ := stokes t ht h ⟨hh.1,hh.2.trans_le (min_le_left ..)⟩
      have widen : C*h*(1+|Real.log h|)≤C*h*(2+|Real.log h|) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg cp hh.1.le)
      exact ⟨dif,val.trans widen,input.trans widen,energy⟩)
  have narrow := (window (1/2) (right_mem_Icc.mpr lh.le)).1.2.trans_le (min_le_right d (cap/2))
  refine ⟨σ,spos,by linarith,?_,e,ei,?_⟩
  · intro t ht
    obtain ⟨loc,err⟩ := window t ht
    exact ⟨⟨loc.1,loc.2.trans_le le⟩,err⟩
  · intro i
    obtain ⟨loc,rest⟩ := hits i
    exact ⟨⟨loc.1,loc.2.trans_le le⟩,rest⟩

end Waterdrop.Lens
