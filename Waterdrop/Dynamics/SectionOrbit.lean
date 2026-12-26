module

public import Waterdrop.Statement
public import PlanarDynamics.PositiveClock

@[expose] public section

/-! A full-time solution with a specified least period, transverse cut
and whole-orbit image, obtained from an angular parametrization. -/

noncomputable section
namespace Waterdrop
open Set Function Hilbert16Target PlanarDynamics

/-- A periodic physical solution and its first return to an actual section.
Avoidance of the closure permits later localization of the return. -/
structure SectionOrbit (X : PolynomialVectorField) (O cut : Set Plane)
    (start : Plane) (T : ℝ) (γ : ℝ→Plane) : Prop where
  solves : ∀ t, HasDerivAt γ (fieldValue X (γ t)) t
  initial : γ 0=start
  periodic : Periodic γ T
  first : IsFirstReturn γ cut T
  avoids_closure : ∀ t∈Ioo 0 T, γ t∉closure cut
  range_eq : range γ=O

namespace SectionOrbit
variable {X : PolynomialVectorField} {O cut : Set Plane} {z : Plane} {T : ℝ} {γ : ℝ→Plane}

/-- For a polynomial field the physical trajectory is the canonical ODE
solution from its section point, at every positive and negative time. -/
theorem canonical (f : SectionOrbit X O cut z T γ) : QuarticCompanion.solutionValue (fieldValue X) z=γ := by
  have smooth : ContDiff ℝ 1 (fieldValue X) :=
    contDiff_pi.mpr fun i => (AnalyticOnNhd.eval_mvPolynomial (X i)).contDiff
  exact funext fun _ => QuarticCompanion.solutionValue_eq_of_solution _ smooth z univ ordConnected_univ (mem_univ 0)
    γ f.initial (fun t _ => f.solves t) (mem_univ _)

theorem closes (f : SectionOrbit X O cut z T γ) : γ T=z := by
  simpa only [zero_add,f.initial] using f.periodic 0

theorem least_period (f : SectionOrbit X O cut z T γ) : IsLeast {s : ℝ | 0<s ∧ Periodic γ s} T := by
  refine ⟨⟨f.first.positive,f.periodic⟩,?_⟩
  intro s hs
  apply f.first.isLeast.2
  have eq : γ s=γ 0 := by simpa only [zero_add] using hs.2 0
  exact ⟨hs.1,eq.symm ▸ f.first.starts⟩

theorem one_turn (f : SectionOrbit X O cut z T γ) : γ '' Icc 0 T=O := by
  simpa only [zero_add,f.range_eq] using f.periodic.image_Icc f.first.positive 0

theorem first_time (f : SectionOrbit X O cut z T γ) : firstReturnTime γ cut=T :=
  f.first.firstReturnTime_eq

theorem solution (f : SectionOrbit X O cut z T γ) : PeriodicSolution X γ T := by
  refine ⟨f.first.positive,f.periodic,f.solves,T/2,0,?_⟩
  have pos := f.first.positive
  exact fun eq => f.first.avoids (T/2) ⟨by linarith,by linarith⟩ (eq.symm ▸ f.first.starts)

theorem orbit (f : SectionOrbit X O cut z T γ) : PeriodicOrbit X O := ⟨γ,T,f.solution,f.range_eq⟩

theorem restrict (f : SectionOrbit X O cut z T γ) {short : Set Plane} (sub : short⊆cut) (mem : z∈short) :
    SectionOrbit X O short z T γ := by
  refine ⟨f.solves,f.initial,f.periodic,⟨f.first.positive,f.initial.symm ▸ mem,f.closes.symm ▸ mem,
    fun t ht h => f.first.avoids t ht (sub h)⟩,fun t ht h => f.avoids_closure t ht (closure_mono sub h),f.range_eq⟩

/-- The physical period is exactly the integral of reciprocal angular
speed. One-turn integrals of continuous angular observables use this very
same solution and time change. -/
theorem of_angle (X : PolynomialVectorField) (a v : ℝ→Plane) (w : ℝ→ℝ) (turn : ℝ)
    (pos : 0<turn) (hd : ∀ t, HasDerivAt a (v t) t) (scale : ∀ t, w t • v t=fieldValue X (a t))
    (wc : Continuous w) (wp : ∀ t, 0<w t) (rep : Periodic w turn) (cycle : Periodic a turn)
    {cut : Set Plane} (start : a 0∈cut) (avoid : ∀ t∈Ioo 0 turn, a t∉closure cut) :
    ∃ γ : ℝ→Plane, SectionOrbit X (range a) cut (a 0) (elapsed w turn) γ ∧
      ∀ b : Plane→ℝ, ContinuousOn b (range a) →
        (∫ t in 0..elapsed w turn, b (γ t))=∫ t in 0..turn, b (a t)/w t := by
  let clock := angularClock pos wc wp rep
  obtain ⟨ode,period,initial,image,least⟩ := clock.periodic_flight a v (fieldValue X) cut hd scale cycle start
    (fun t ht h => avoid t ht (subset_closure h))
  let γ := fun t => a (clock.phase t)
  have base : γ 0=a 0 := initial
  have first : IsFirstReturn γ cut clock.period :=
    ⟨clock.period_pos,base.symm ▸ start,least.1.2,fun t ht h => ht.2.not_ge (least.2 ⟨ht.1,h⟩)⟩
  refine ⟨γ,⟨ode,initial,period,first,fun t ht => avoid _ (clock.phase_mem_first_turn ht),image⟩,?_⟩
  intro b hb
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have cb : Continuous (fun t => b (a t)) := hb.comp_continuous ca (fun t => mem_range_self t)
  have ic := clock.integral_one_turn wc (fun t => b (a t)/w t) (cb.div wc (fun t => (wp t).ne'))
  refine Eq.trans ?_ ic
  apply intervalIntegral.integral_congr
  intro t _
  change b (a (clock.phase t))=w (clock.phase t)*(b (a (clock.phase t))/w (clock.phase t))
  field_simp [(wp (clock.phase t)).ne']

end SectionOrbit
end Waterdrop
