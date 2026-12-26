module

public import Waterdrop.Dynamics.BoundaryGreen

@[expose] public section

/-! Stokes' formula for the actual positive-energy oval. One radial
parameter rectangle covers the superlevel up to a null ray. -/

noncomputable section
namespace Waterdrop.Lens.ChordExtension
open Set Function MeasureTheory PlaneCurvature RuledGreen PolarBoundary
open scoped ContDiff

theorem oval_green {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (a b S : ChordExtension.Family) {r : Region}
    (positive : ∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S) (u : ℝ)
    {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) :
    ovalIntegral p c a b S h u=∫ z in superlevel p h, curlDensity a b S (z,u) := by
  let U := superlevel p h
  let f := levelPath p c h
  let C := fun _ : ℝ => coord c
  let V := radialVector U c
  let w := cartesianForm a b S u
  have dom := g.polar_domain hh
  have sm (t : ℝ) : ContDiffAt ℝ ω f t := ContDiffAt.comp (g := uncurry (levelPath p c))
    (f := fun s => (h,s)) t (g.analytic_path hh) (contDiffAt_const.prodMk contDiffAt_id)
  have vder (t : ℝ) : HasDerivAt V (coord (deriv f t)) t :=
    coord.hasFDerivAt.comp_hasDerivAt t ((g.angle_derivative hh t).sub_const c)
  have tan (q : XY) : tangent C V q=q.1 • coord (deriv f q.2) := by simp [tangent,C,(vder _).deriv]
  have rep : Periodic f (2*Real.pi) := path_periodic U c
  have seam : V (-Real.pi)=V Real.pi := by
    have turn := rep (-Real.pi)
    rw [show -Real.pi+2*Real.pi=Real.pi by ring] at turn
    exact congrArg (fun z => coord (z-c)) turn.symm
  have one := integral_curl w C V (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_pos])
    (fun _ _ => contDiffAt_const) (fun t _ => coord.contDiff.contDiffAt.comp t ((sm t).sub contDiffAt_const))
    (fun q hq => by
      apply smooth_cartesian
      exact (positive_on_closed g positive (closure_mono (show U⊆lensSet _ from fun _ hz => hz.1)
        (dom.fill_mem_closure q hq.1)) u).ne')
    (fun q hq => by
      rw [tan]
      have area := g.angle_area hh q.2
      change (f q.2 0-c 0)*(q.1*deriv f q.2 1)-(f q.2 1-c 1)*(q.1*deriv f q.2 0)≥0
      have fact := mul_nonneg hq.1.1.le (show 0 ≤ squareRadius (f q.2-c) by unfold squareRadius; positivity)
      unfold PolarBoundary.area at area
      change (f q.2 0-c 0)*deriv f q.2 1-(f q.2 1-c 1)*deriv f q.2 0=squareRadius (f q.2-c) at area
      rw [← area] at fact
      linarith only [show q.1*((f q.2 0-c 0)*deriv f q.2 1-(f q.2 1-c 1)*deriv f q.2 0)=
        (f q.2 0-c 0)*(q.1*deriv f q.2 1)-(f q.2 1-c 1)*(q.1*deriv f q.2 0) by ring,fact])
    dom.fill_injective (fun s _ => by simp only [side,fill,C,seam])
  have image : fill C V '' inner (-Real.pi) Real.pi =ᵐ[volume] coord.symm ⁻¹' U := dom.fill_image_ae
  rw [(setIntegral_congr_set (f := w.curl) image).trans (area_coordinates a b S u U)] at one
  have start (t : ℝ) : edge w C V (0,t)=0 := by simp [edge,tan,Form.read]
  have stop (t : ℝ) : edge w C V (1,t)=ovalForm a b S u (f t) (deriv f t) := by
    have pos : fill C V (1,t)=coord (f t) := by simp [fill,C,V,radialVector,f,U,levelPath]
    rw [edge,pos,tan,one_smul,read_cartesian]
  have dr : Periodic (deriv f) (2*Real.pi) := by
    intro x
    have eq : HasDerivAt (fun t => f (t+2*Real.pi)) (deriv f (x+2*Real.pi)) x :=
      (g.angle_derivative hh (x+2*Real.pi)).comp_add_const x (2*Real.pi)
    rw [funext rep] at eq
    exact eq.deriv.symm
  have periodic : Periodic (fun t => ovalForm a b S u (f t) (deriv f t)) (2*Real.pi) :=
    fun t => congrArg₂ (ovalForm a b S u) (rep t) (dr t)
  have changeStart := periodic.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi+2*Real.pi=Real.pi by ring,zero_add] at changeStart
  simp only [start,stop,intervalIntegral.integral_zero,sub_zero] at one
  exact (one.trans changeStart).symm

/-- Both the physical boundary value used in R09 and every regular value
in R11 are curl integrals over the matching superlevel of the same H. -/
theorem energy_green {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (a b S : ChordExtension.Family) {r : Region}
    (positive : ∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S) (u : ℝ)
    {h : ℝ} (hh : h∈Ico 0 (atPoint p.H c)) :
    energyIntegral p c a b S (h,u)=∫ z in superlevel p h, curlDensity a b S (z,u) := by
  rcases hh.1.eq_or_lt with eq|hp
  · subst h
    have all : superlevel p 0=lensSet (bottomGraph p.m p.d p.α p.θ) :=
      Subset.antisymm (fun _ hz => hz.1) (fun z hz => ⟨hz,g.positive z hz⟩)
    rw [energyIntegral_zero,all,boundary_green g a b S positive]
  · rw [energyIntegral_regular p c a b S hp,oval_green g a b S positive u ⟨hp,hh.2⟩]

end Waterdrop.Lens.ChordExtension
