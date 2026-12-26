module

public import Waterdrop.Dynamics.OvalFlight

@[expose] public section

/-! On any regular energy interval the positive radius at angle zero gives
a signed section with the actual polynomial energy as its coordinate.
Shrinking the interval gives arbitrarily short local sections. -/

noncomputable section
namespace Waterdrop.Lens
open Set Filter Function Hilbert16Target Hilbert16.SeparatrixGap PlaneCurvature PolarBoundary
open scoped Topology ContDiff

structure EnergyWindow (ceiling : ℝ) where
  middle : ℝ
  width : ℝ
  width_pos : 0<width
  lower : 0 ≤ middle-width
  upper : middle+width≤ceiling

namespace EnergyWindow
def labels {H : ℝ} (W : EnergyWindow H) := Ioo (-W.width) W.width

theorem regular {H s : ℝ} (W : EnergyWindow H) (hs : s∈W.labels) : W.middle+s∈Ioo 0 H := by
  obtain ⟨hl,hr⟩ := hs
  exact ⟨by linarith [W.lower],by linarith [W.upper]⟩

/-- A window around any given regular energy, as narrow as prescribed. -/
def around {H h : ℝ} (hh : h∈Ioo 0 H) {a : ℝ} (ha : 0<a) : EnergyWindow H where
  middle := h
  width := min a (min h (H-h))/2
  width_pos := half_pos (lt_min ha (lt_min hh.1 (sub_pos.mpr hh.2)))
  lower := by linarith [min_le_right a (min h (H-h)),min_le_left h (H-h),hh.1]
  upper := by linarith [min_le_right a (min h (H-h)),min_le_right h (H-h),hh.2]

theorem around_width_lt {H h a : ℝ} (hh : h∈Ioo 0 H) (ha : 0<a) : (around hh ha).width<a := by
  change min a (min h (H-h))/2<a
  linarith [min_le_left a (min h (H-h))]

end EnergyWindow

def sectionPoint {p : Parameters} {c : Space} (W : EnergyWindow (atPoint p.H c)) (s : ℝ) : Space :=
  levelPath p c (W.middle+s) 0

theorem EnergyGeometry.analytic_sectionPoint {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (W : EnergyWindow (atPoint p.H c)) {s : ℝ} (hs : s∈W.labels) :
    ContDiffAt ℝ ω (sectionPoint W) s := by
  have arg : ContDiffAt ℝ ω (fun u : ℝ => (W.middle+u,(0 : ℝ))) s :=
    (contDiffAt_const.add contDiffAt_id).prodMk contDiffAt_const
  exact ContDiffAt.comp (g := Function.uncurry (levelPath p c))
    (f := fun u : ℝ => (W.middle+u,(0 : ℝ))) s (g.analytic_path (t := 0) (W.regular hs)) arg

theorem EnergyGeometry.section_energy {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (W : EnergyWindow (atPoint p.H c)) {s : ℝ} (hs : s∈W.labels) : atPoint p.H (sectionPoint W s)=W.middle+s :=
  (g.on_level (W.regular hs) 0).2

theorem EnergyGeometry.section_gradient {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (W : EnergyWindow (atPoint p.H c)) {s : ℝ} (hs : s∈W.labels) :
    atPoint (MvPolynomial.pderiv 0 p.H) (sectionPoint W s)*deriv (sectionPoint W) s 0+
    atPoint (MvPolynomial.pderiv 1 p.H) (sectionPoint W s)*deriv (sectionPoint W) s 1=1 := by
  have d := ((g.analytic_sectionPoint W hs).differentiableAt (by simp)).hasDerivAt
  have ev : (fun u => atPoint p.H (sectionPoint W u))=ᶠ[𝓝 s] (fun u => W.middle+u) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) (fun _ hu => g.section_energy W hu)
  exact (atPoint_along p.H d).deriv.symm.trans (ev.deriv_eq.trans (by simp))

def EnergyGeometry.signedSection {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (W : EnergyWindow (atPoint p.H c)) : SignedSection where
  radius := W.width
  radius_pos := W.width_pos
  parametrization := sectionPoint W
  parametrization_smooth := fun _ hs => ((g.analytic_sectionPoint W hs).of_le (by simp)).contDiffWithinAt
  coordinateDomain := univ
  coordinateDomain_open := isOpen_univ
  coordinate := fun z => atPoint p.H z-W.middle
  coordinate_smooth := (((smooth_atPoint p.H).sub contDiff_const).of_le (by simp)).contDiffOn
  image_in_domain := fun _ _ => mem_univ _
  left_inverse := fun s hs => by simp [g.section_energy W hs]
  regular := by
    intro s hs zero
    have grad := g.section_gradient W hs
    simp [zero] at grad

theorem EnergyGeometry.section_image {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (W : EnergyWindow (atPoint p.H c)) (z : Space) :
    z∈(g.signedSection W).image ↔ z∈lensSet (bottomGraph p.m p.d p.α p.θ) ∧
      z∈sectionRay c ∧ atPoint p.H z-W.middle∈W.labels := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    have hh := W.regular hs
    refine ⟨(g.on_level hh 0).1,(g.polar_domain hh).path_zero_section,?_⟩
    change atPoint p.H (sectionPoint W s)-W.middle∈W.labels
    rw [g.section_energy W hs,add_sub_cancel_left]
    exact hs
  · rintro ⟨hz,ray,hs⟩
    let h := atPoint p.H z
    have hh : h∈Ioo 0 (atPoint p.H c) := by simpa [h] using W.regular hs
    have fr : z∈frontier (superlevel p h) := by
      unfold superlevel
      rw [(g.levels h hh).1.frontier_eq]
      exact ⟨hz,rfl⟩
    have loc : place c 0 (z 0-c 0)=z := by
      funext i
      fin_cases i
      · change c 0+(z 0-c 0)*Real.cos 0=z 0
        simp
      · change c 1+(z 0-c 0)*Real.sin 0=z 1
        simpa using ray.1.symm
    have root := ((g.polar_domain hh).on_ray 0 (sub_nonneg.mpr ray.2.le)).1 (loc.symm ▸ fr)
    refine ⟨h-W.middle,hs,?_⟩
    change place c 0 (radius (superlevel p (W.middle+(h-W.middle))) c 0)=z
    rwa [show W.middle+(h-W.middle)=h by ring,← root]

/-- The signed-section determinant is exactly minus the physical speed
at zero perturbation, for every energy label of the chosen interval. -/
theorem EnergyGeometry.section_transversality {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (A : Waterdrop.Family) (eq : A.H=p.H) (W : EnergyWindow (atPoint p.H c)) {s : ℝ} (hs : s∈W.labels) :
    area (deriv (g.signedSection W).parametrization s) (fieldValue (A.field 0) (sectionPoint W s))=
      -atPoint A.S (sectionPoint W s) := by
  rw [unperturbed_value,eq]
  change deriv (sectionPoint W) s 0* -(atPoint A.S (sectionPoint W s)*atPoint (MvPolynomial.pderiv 0 p.H) (sectionPoint W s))-
    deriv (sectionPoint W) s 1*(atPoint A.S (sectionPoint W s)*atPoint (MvPolynomial.pderiv 1 p.H) (sectionPoint W s))=_
  linear_combination -(atPoint A.S (sectionPoint W s))*(g.section_gradient W hs)

def sectionHeight (c z : Space) : ℝ := z 1-c 1

theorem EnergyGeometry.section_normal {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (A : Waterdrop.Family) (eq : A.H=p.H)
    (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z)
    {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) :
    0<fderiv ℝ (sectionHeight c) (levelPath p c h 0) (fieldValue (A.field 0) (levelPath p c h 0)) := by
  let z := levelPath p c h 0
  have hd : HasFDerivAt (sectionHeight c) (ContinuousLinearMap.proj 1 : Space→L[ℝ]ℝ) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt.sub_const (c 1)
  rw [hd.fderiv,unperturbed_value,eq]
  change 0< -(atPoint A.S z*atPoint (MvPolynomial.pderiv 0 p.H) z)
  have neg := g.radial_derivative_neg hh 0
  simp [direction] at neg
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (speed z (g.on_level hh 0).1) neg)

end Waterdrop.Lens
