module

public import Waterdrop.Dynamics.GeometricWitness
public import Waterdrop.Dynamics.SectionOrbit
public import Waterdrop.Lens.PolarLevels

@[expose] public section

/-! Full-time physical orbits and their first returns on every positive
regular level of the same deformed Waterdrop field. -/

noncomputable section
namespace Waterdrop
open Set Function Hilbert16Target PlanarDynamics PlaneCurvature PolarBoundary ConvexLevels
open scoped Topology ContDiff

theorem unperturbed_value (A : Family) (z : Space) : fieldValue (A.field 0) z=
    ![atPoint A.S z*atPoint (MvPolynomial.pderiv 1 A.H) z,-(atPoint A.S z*atPoint (MvPolynomial.pderiv 0 A.H) z)] := by
  funext i
  fin_cases i <;> simp [fieldValue,Family.field,Family.drift,atPoint,toReal]

namespace Lens

def turnSpeed (A : Waterdrop.Family) (p : Parameters) (c : Space) (h t : ℝ) :=
  angularRate A c (levelPath p c h t)

def turnTime (A : Waterdrop.Family) (p : Parameters) (c : Space) (h : ℝ) : ℝ :=
  elapsed (turnSpeed A p c h) (2*Real.pi)

theorem EnergyGeometry.mem_energyOval {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (A : Waterdrop.Family) (eq : A.H=p.H) {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) (t : ℝ) :
    levelPath p c h t∈energyOval A (bottomGraph p.m p.d p.α p.θ) h :=
  ⟨(g.on_level hh t).1,eq.symm ▸ (g.on_level hh t).2⟩

theorem EnergyGeometry.physical_tangent {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (A : Waterdrop.Family) (eq : A.H=p.H) {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) (t : ℝ) :
    turnSpeed A p c h t • deriv (levelPath p c h) t=fieldValue (A.field 0) (levelPath p c h t) := by
  let a := levelPath p c h
  let v := deriv a t
  let z := a t
  have first := (atPoint_along A.H (g.angle_derivative hh t)).deriv
  have constant : (fun u => atPoint A.H (a u))=fun _ => h := funext fun u => (g.mem_energyOval A eq hh u).2
  have normal : atPoint (MvPolynomial.pderiv 0 A.H) z*v 0+atPoint (MvPolynomial.pderiv 1 A.H) z*v 1=0 := by
    rw [show (fun u => atPoint A.H (levelPath p c h u))=(fun _ => h) from constant,deriv_const] at first
    exact first.symm
  have sq : squareRadius (z-c)=(levelRadius p c h t)^2 := place_square ..
  have nz : squareRadius (z-c)≠0 := sq ▸ pow_ne_zero _ ((g.polar_domain hh).radius_pos t).ne'
  change (area (z-c) (fieldValue (A.field 0) z)/squareRadius (z-c)) • v=fieldValue (A.field 0) z
  rw [unperturbed_value]
  exact scaled_tangent nz normal (g.angle_area hh t)

theorem EnergyGeometry.analytic_turnSpeed {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (A : Waterdrop.Family) {h t : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) :
    ContDiffAt ℝ ω (Function.uncurry (turnSpeed A p c)) (h,t) := by
  let z := Function.uncurry (levelPath p c)
  have pathSmooth : ContDiffAt ℝ ω z (h,t) := g.analytic_path hh
  have comp (i : Fin 2) : ContDiffAt ℝ ω (fun q => fieldValue (A.field 0) (z q) i) (h,t) :=
    (AnalyticOnNhd.eval_mvPolynomial (A.field 0 i)).contDiff.contDiffAt.comp (h,t) pathSmooth
  have co (i : Fin 2) : ContDiffAt ℝ ω (fun q => z q i-c i) (h,t) :=
    (contDiffAt_pi.mp pathSmooth i).sub contDiffAt_const
  change ContDiffAt ℝ ω (fun q => ((z q 0-c 0)*fieldValue (A.field 0) (z q) 1-
      (z q 1-c 1)*fieldValue (A.field 0) (z q) 0)/((z q 0-c 0)^2+(z q 1-c 1)^2)) (h,t)
  apply (((co 0).mul (comp 1)).sub ((co 1).mul (comp 0))).div (((co 0).pow 2).add ((co 1).pow 2))
  change squareRadius (place c t (levelRadius p c h t)-c)≠0
  rw [place_square]
  exact pow_ne_zero _ ((g.polar_domain hh).radius_pos t).ne'

theorem EnergyGeometry.turnSpeed_pos {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (A : Waterdrop.Family) (eq : A.H=p.H)
    (hs : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z) {h : ℝ}
    (hh : h∈Ioo 0 (atPoint p.H c)) (t : ℝ) : 0<turnSpeed A p c h t := by
  obtain ⟨δ,pos,bound⟩ := g.angular_lower_bound A eq hs hh
  exact pos.trans_le (bound _ (g.mem_energyOval A eq hh t))

/-- The same full-time ODE solution computes elapsed time, the one-turn
image, the least return to the right ray, and time integrals of observables. -/
theorem EnergyGeometry.oval_flight {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (A : Waterdrop.Family) (eq : A.H=p.H)
    (hs : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z) {h : ℝ}
    (hh : h∈Ioo 0 (atPoint p.H c)) :
    let O := energyOval A (bottomGraph p.m p.d p.α p.θ) h
    ∃ γ : ℝ→Space, SectionOrbit (A.field 0) O (sectionRay c) (levelPath p c h 0) (turnTime A p c h) γ ∧
      ∀ b : Space→ℝ, ContinuousOn b O →
        (∫ t in 0..turnTime A p c h, b (γ t))=∫ t in 0..2*Real.pi, b (levelPath p c h t)/turnSpeed A p c h t := by
  intro O
  have range_eq : range (levelPath p c h)=O := by
    dsimp [O,energyOval]
    rw [eq]
    exact g.range_levelPath hh
  have wp := g.turnSpeed_pos A eq hs hh
  have wc : Continuous (turnSpeed A p c h) := continuous_iff_continuousAt.mpr fun t =>
    ((g.analytic_turnSpeed A hh).comp t (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
  have cycle := path_periodic (superlevel p h) c
  have rep : Periodic (turnSpeed A p c h) (2*Real.pi) := fun t => congrArg (angularRate A c) (cycle t)
  rw [← range_eq]
  exact SectionOrbit.of_angle (A.field 0) (levelPath p c h) _ _ _ (by positivity) (g.angle_derivative hh)
    (g.physical_tangent A eq hh) wc wp rep cycle (g.polar_domain hh).path_zero_section
    (fun _ ht => (g.polar_domain hh).path_avoids ht)

/-- Physical periods vary smoothly throughout the open regular-energy
interval. The statement permits divergence at its endpoints. -/
theorem EnergyGeometry.smooth_turnTime {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (A : Waterdrop.Family) (eq : A.H=p.H)
    (hs : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z) :
    ContDiffOn ℝ ∞ (turnTime A p c) (Ioo 0 (atPoint p.H c)) := by
  let f := fun h t : ℝ => (turnSpeed A p c h t)⁻¹
  apply ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume) (f := f) isOpen_Ioo
  intro q hq
  exact (((g.analytic_turnSpeed A hq.1).inv (g.turnSpeed_pos A eq hs hq.1 q.2).ne').of_le
    (by simp)).contDiffWithinAt

theorem EnergyGeometry.periodLens {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (A : Waterdrop.Family) (eq : A.H=p.H)
    (hs : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z) :
    PeriodLens A (bottomGraph p.m p.d p.α p.θ) c := by
  refine ⟨g.smooth_bottom,g.endpoints,g.negative,g.center_mem,(drift_zero_iff (hs _ g.center_mem).ne').2
    (eq.symm ▸ g.center_critical),eq.symm ▸ g.positive,eq.symm ▸ g.boundary_zero,eq.symm ▸ g.strict_max,?_⟩
  intro h hh
  rw [eq] at hh
  obtain ⟨γ,flight,_⟩ := g.oval_flight A eq hs hh
  refine ⟨flight.orbit,?_,?_⟩
  · unfold energyOval
    rw [eq]
    exact (g.levels _ hh).1.circle
  · intro z hz
    refine ⟨hz.2,?_⟩
    rw [eq]
    exact (g.levels _ hh).2 z ⟨hz.1,eq ▸ hz.2⟩

end Lens
end Waterdrop
