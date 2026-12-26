module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.Order.IntermediateValue

/-! Time parametrization of a positively traversed periodic curve. -/

@[expose] public section

namespace PlanarDynamics

open Set Filter Function MeasureTheory
open scoped Topology

/-- Physical time needed to traverse the angular interval from zero to θ. -/
noncomputable def elapsed (speed : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ u in 0..θ, (speed u)⁻¹

/-- A strictly increasing phase on all real time. One physical period advances
the phase by exactly one geometric turn. -/
structure AngularClock (speed : ℝ → ℝ) (turn : ℝ) where
  phase : ℝ ≃o ℝ
  period : ℝ
  period_pos : 0 < period
  phase_zero : phase 0 = 0
  advance : ∀ t, phase (t + period) = phase t + turn
  phase_deriv : ∀ t, HasDerivAt (fun u => phase u) (speed (phase t)) t

/-- Construct the clock by inverting the integral of reciprocal angular speed. -/
noncomputable def angularClock {speed : ℝ → ℝ} {turn : ℝ} (hturn : 0 < turn)
    (hc : Continuous speed) (hp : ∀ θ, 0 < speed θ) (hrep : Periodic speed turn) :
    AngularClock speed turn := by
  let τ := elapsed speed
  have hw : Continuous (fun u => (speed u)⁻¹) := hc.inv₀ (fun u => (hp u).ne')
  have hperiod : Periodic (fun u => (speed u)⁻¹) turn := fun u => congrArg Inv.inv (hrep u)
  have hd (θ : ℝ) : HasDerivAt τ (speed θ)⁻¹ θ :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 θ)
      hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
  have hm : StrictMono τ := strictMono_of_deriv_pos (fun x => by rw [(hd x).deriv]; exact inv_pos.mpr (hp x))
  have hzero : τ 0 = 0 := by simp [τ, elapsed]
  have hT : 0 < τ turn := hzero ▸ hm hturn
  have hs : Surjective τ := (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).surjective
    (hperiod.tendsto_atTop_intervalIntegral_of_pos hT hturn)
    (hperiod.tendsto_atBot_intervalIntegral_of_pos hT hturn)
  let e : ℝ ≃o ℝ := hm.orderIsoOfSurjective τ hs
  have e_eq (u : ℝ) : e u = τ u := rfl
  refine ⟨e.symm, τ turn, hT, ?_, ?_, ?_⟩
  · apply e.injective
    rw [e.apply_symm_apply, e_eq, hzero]
  · intro t
    apply e.injective
    rw [e.apply_symm_apply, e_eq]
    have h := hperiod.intervalIntegral_add_eq_add 0 (e.symm t) (fun a b => hw.intervalIntegrable a b)
    have he : e (e.symm t + turn) = e (e.symm t) + τ turn := by
      simpa only [e_eq, τ, elapsed, zero_add] using h
    rw [e.apply_symm_apply] at he
    exact he.symm
  · intro t
    have h := (hd (e.symm t)).of_local_left_inverse
      (g := (e.symm : ℝ → ℝ)) e.symm.continuous.continuousAt (inv_ne_zero (hp _).ne')
      (Eventually.of_forall (fun u => e.apply_symm_apply u))
    simpa only [inv_inv] using h

namespace AngularClock

variable {speed : ℝ → ℝ} {turn : ℝ} (c : AngularClock speed turn)

theorem phase_period : c.phase c.period = turn := by
  simpa only [zero_add, c.phase_zero] using c.advance 0

theorem phase_mem_first_turn {t : ℝ} (ht : t ∈ Ioo 0 c.period) :
    c.phase t ∈ Ioo 0 turn := by
  constructor
  · simpa only [c.phase_zero] using c.phase.strictMono ht.1
  · simpa only [c.phase_period] using c.phase.strictMono ht.2

/-- Line integrals may be computed in angle over exactly one geometric turn. -/
theorem integral_one_turn (hs : Continuous speed) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ t in 0..c.period, speed (c.phase t) * g (c.phase t)) = ∫ u in 0..turn, g u := by
  have H := intervalIntegral.integral_deriv_smul_comp (a := 0) (b := c.period)
    (fun t _ => c.phase_deriv t) (hs.comp c.phase.continuous).continuousOn hg
  simpa only [smul_eq_mul, Function.comp_apply, c.phase_zero, c.phase_period] using H

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If one positive geometric turn avoids the whole section in its interior,
its physical traverse is a genuine first return. The path solves the specified
autonomous equation and has the same image as the angle parametrization. -/
theorem periodic_flight (path tangent : ℝ → E) (field : E → E) (sectionSet : Set E)
    (hd : ∀ θ, HasDerivAt path (tangent θ) θ)
    (hfield : ∀ θ, speed θ • tangent θ = field (path θ))
    (hperiod : Periodic path turn) (hstart : path 0 ∈ sectionSet)
    (havoid : ∀ θ ∈ Ioo 0 turn, path θ ∉ sectionSet) :
    let γ := fun t => path (c.phase t)
    (∀ t, HasDerivAt γ (field (γ t)) t) ∧ Periodic γ c.period ∧
    γ 0 = path 0 ∧ range γ = range path ∧
    IsLeast {t : ℝ | 0 < t ∧ γ t ∈ sectionSet} c.period := by
  dsimp only
  have hrep : Periodic (fun t => path (c.phase t)) c.period := fun t => by
    change path (c.phase (t + c.period)) = path (c.phase t)
    rw [c.advance, hperiod]
  refine ⟨fun t => (hfield _ ▸ (hd (c.phase t)).scomp t (c.phase_deriv t)), hrep, ?_, ?_, ?_⟩
  · rw [c.phase_zero]
  · exact c.phase.surjective.range_comp path
  · refine ⟨⟨c.period_pos, ?_⟩, ?_⟩
    · rwa [c.phase_period, ← zero_add turn, hperiod]
    · intro t ht
      by_contra! h
      exact havoid _ (c.phase_mem_first_turn ⟨ht.1, h⟩) ht.2

end AngularClock
end PlanarDynamics
