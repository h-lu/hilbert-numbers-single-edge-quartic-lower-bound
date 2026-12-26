module

public import Waterdrop.Dynamics.ReturnVariation

@[expose] public section

/-! Confinement and angular orientation of whole perturbed first-return
flights, using the compact reference orbit up to the moving return time. -/

noncomputable section
namespace Waterdrop.Lens
open Set Filter Function Hilbert16Target PlaneCurvature PolarBoundary PlanarDynamics QuarticCompanion
open scoped Topology ContDiff

theorem EnergyGeometry.angular_area_pos {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (A : Waterdrop.Family) (energy : A.H=p.H) {z : Space} (inside : z∈lensSet (bottomGraph p.m p.d p.α p.θ))
    (nz : z≠c) (speed : 0<atPoint A.S z) :
    0<area (z-c) (fieldValue (A.field 0) z) := by
  have inward := mul_pos speed (g.inward z inside nz)
  rw [unperturbed_value,energy]
  change 0<(z 0-c 0)* -(atPoint A.S z*atPoint (MvPolynomial.pderiv 0 p.H) z)-
    (z 1-c 1)*(atPoint A.S z*atPoint (MvPolynomial.pderiv 1 p.H) z)
  linarith only [inward]

namespace SectionReturns
variable {p : Parameters} {c : Space} {g : EnergyGeometry p c} {A : Waterdrop.Family}
variable {W : EnergyWindow (atPoint p.H c)} (R : SectionReturns g A W)

def turnImage (ε s : ℝ) : Set Space := (fun t => R.flow ((ε,s),t)) '' Icc 0 (R.time (ε,s))

theorem reference_image (energy : A.H=p.H)
    (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z)
    {s : ℝ} (hs : s∈R.labels) :
    R.turnImage 0 s=energyOval A (bottomGraph p.m p.d p.α p.θ) (W.middle+s) := by
  obtain ⟨time,agree⟩ := R.reference s hs
  have flight := (g.signed_flight A energy speed W ((R.signed 0 R.zero_mem).input_range hs)).1
  calc
    _ = (sectionFlow (p:=p) (c:=c) A W s) '' Icc 0 (R.time (0,s)) := Set.image_congr agree
    _ = _ := time ▸ flight.one_turn

/-- Any open condition on the parameter and the whole reference image
persists on all nearby closed flight segments. -/
theorem eventually_flight_in {s : ℝ} (hs : s∈R.labels) {O : Set (ℝ×Space)}
    (op : IsOpen O) (base : ∀ z∈R.turnImage 0 s, ((0:ℝ),z)∈O) :
    ∀ᶠ q : ℝ×ℝ in 𝓝 (0,s), ∀ z∈R.turnImage q.1 q.2, (q.1,z)∈O := by
  have dom : ((0:ℝ),s)∈Ioo (-R.δ) R.δ ×ˢ R.labels := ⟨R.zero_mem,hs⟩
  have time := (R.signed _ R.zero_mem).first s hs
  have live := eventually_forall_Icc_varying_time (τ:=R.time) (p:=((0:ℝ),s))
    (R:=fun (q : ℝ×ℝ) (t : ℝ) => (q.1,R.flow (q,t))∈O) time.positive
    (R.time_regular.continuousOn.continuousAt ((isOpen_Ioo.prod R.open_labels).mem_nhds dom)) rfl (by
      intro t ht
      have pos : ((0:ℝ),R.flow ((0,s),t))∈O := base _ (mem_image_of_mem _ ht)
      have cont : ContinuousAt (fun u : (ℝ×ℝ)×ℝ => (u.1.1,R.flow u)) ((0,s),t) :=
        (continuous_fst.comp continuous_fst).continuousAt.prodMk (R.flight _ dom _ ht).1.continuousAt
      exact cont.tendsto (op.mem_nhds pos))
  filter_upwards [live] with q h z hz
  obtain ⟨t,ht,rfl⟩ := hz
  exact h t ht

theorem in_energy_band {s l u : ℝ} (hs : s∈R.labels) (range : W.middle+s∈Ioo l u)
    (energy : A.H=p.H) (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z) :
    ∀ᶠ q : ℝ×ℝ in 𝓝 (0,s), ∀ z∈R.turnImage q.1 q.2,
      z∈lensSet (bottomGraph p.m p.d p.α p.θ) ∧ atPoint p.H z∈Ioo l u ∧
        0<area (z-c) (fieldValue (A.field q.1) z) := by
  let O := {v : ℝ×Space | v.2∈lensSet (bottomGraph p.m p.d p.α p.θ) ∧ atPoint p.H v.2∈Ioo l u ∧
    0<area (v.2-c) (fieldValue (A.field v.1) v.2)}
  have ang : Continuous (fun v : ℝ×Space => area (v.2-c) (fieldValue (A.field v.1) v.2)) := by
    have vec := A.smooth_field.continuous
    have x (i : Fin 2) : Continuous (fun v : ℝ×Space => (v.2-c) i) :=
      (continuous_apply i).comp ((continuous_snd : Continuous (Prod.snd : ℝ×Space→Space)).sub continuous_const)
    have y (i : Fin 2) := (continuous_apply i).comp vec
    exact ((x 0).mul (y 1)).sub ((x 1).mul (y 0))
  have op : IsOpen O := by
    change IsOpen ((Prod.snd ⁻¹' lensSet _) ∩ ((fun v : ℝ×Space => atPoint p.H v.2) ⁻¹' Ioo l u ∩
      {v : ℝ×Space | 0<area (v.2-c) (fieldValue (A.field v.1) v.2)}))
    exact (g.open_lens.preimage continuous_snd).inter
      ((isOpen_Ioo.preimage ((smooth_atPoint p.H).continuous.comp continuous_snd)).inter (isOpen_lt continuous_const ang))
  apply R.eventually_flight_in (O:=O) hs op
  intro z hz
  rw [R.reference_image energy speed hs] at hz
  obtain ⟨inside,level⟩ := hz
  rw [energy] at level
  have hreg := W.regular ((R.signed _ R.zero_mem).input_range hs)
  have off : z≠c := by rintro rfl; exact hreg.2.ne level.symm
  exact ⟨inside,level.symm ▸ range,g.angular_area_pos A energy inside off (speed z inside)⟩

end SectionReturns
end Waterdrop.Lens
