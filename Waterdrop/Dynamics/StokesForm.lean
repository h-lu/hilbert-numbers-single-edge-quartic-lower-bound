module

public import Waterdrop.Dynamics.OvalIntegral
public import Waterdrop.Analysis.RuledGreen
public import Waterdrop.Analysis.PolarFill

@[expose] public section

/-! The independent-input one-form and its spatial curl in physical
Cartesian coordinates. Its smoothness uses positivity of the same speed. -/

noncomputable section
namespace Waterdrop.Lens.ChordExtension
open Set Filter MeasureTheory PlaneCurvature RuledGreen PolarBoundary
open scoped ContDiff Topology

def coefficient (A S : ChordExtension.Family) (q : XY×ℝ) :=
  atInput q.1.1 q.1.2 q.2 A / atInput q.1.1 q.1.2 q.2 S

def cartesianForm (a b S : ChordExtension.Family) (t : ℝ) : Form where
  P z := coefficient a S (z,t)
  Q z := coefficient b S (z,t)

theorem read_cartesian (a b S : ChordExtension.Family) (t : ℝ) (z v : Space) :
    (cartesianForm a b S t).read (coord z) (coord v)=ovalForm a b S t z v := by
  unfold Form.read cartesianForm coefficient ovalForm
  change atInput (z 0) (z 1) t a / atInput (z 0) (z 1) t S * v 0 +
    atInput (z 0) (z 1) t b / atInput (z 0) (z 1) t S * v 1 = _
  ring

theorem smooth_coefficient (A S : ChordExtension.Family) (q : XY×ℝ)
    (pos : atInput q.1.1 q.1.2 q.2 S≠0) : ContDiffAt ℝ ω (coefficient A S) q := by
  have z : ContDiffAt ℝ ω (fun x : XY×ℝ => coord.symm x.1) q := coord.symm.contDiff.contDiffAt.comp q contDiffAt_fst
  exact (analytic_input z contDiffAt_snd A).div (analytic_input z contDiffAt_snd S) pos

theorem smooth_cartesian (a b S : ChordExtension.Family) (t : ℝ) (z : XY)
    (nz : atInput z.1 z.2 t S≠0) :
    ContDiffAt ℝ ω (cartesianForm a b S t).P z ∧ ContDiffAt ℝ ω (cartesianForm a b S t).Q z := by
  have arg : ContDiffAt ℝ ω (fun x : XY => (x,t)) z := contDiffAt_id.prodMk contDiffAt_const
  exact ⟨(smooth_coefficient a S (z,t) nz).comp (f := fun x => (x,t)) z arg,
    (smooth_coefficient b S (z,t) nz).comp (f := fun x => (x,t)) z arg⟩

def curlDensity (a b S : ChordExtension.Family) (q : Space×ℝ) := (cartesianForm a b S q.2).curl (coord q.1)

/-- The spatial curl is jointly analytic wherever the independent denominator is nonzero. -/
theorem smooth_density (a b S : ChordExtension.Family) (q : Space×ℝ)
    (nz : atInput (q.1 0) (q.1 1) q.2 S≠0) : ContDiffAt ℝ ω (curlDensity a b S) q := by
  let loc := fun z : Space×ℝ => (coord z.1,z.2)
  have arg : ContDiffAt ℝ ω loc q := (coord.contDiff.contDiffAt.comp q contDiffAt_fst).prodMk contDiffAt_snd
  have diffCoord (A : ChordExtension.Family) (v : XY) : ContDiffAt ℝ ω
      (fun z : Space×ℝ => fderiv ℝ (fun x => coefficient A S (x,z.2)) (coord z.1) v) q := by
    have sm := smooth_coefficient A S (loc q) nz
    have d : ContDiffAt ℝ ω (fun x => fderiv ℝ (coefficient A S) x (v,0)) (loc q) :=
      (sm.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const
    apply (d.comp (f := loc) q arg).congr_of_eventuallyEq
    filter_upwards [arg.continuousAt (sm.eventually (by simp))] with z h
    have sc : ContDiffAt ℝ ω (coefficient A S) (coord z.1,z.2) := h
    exact congrArg (fun L : XY→L[ℝ]ℝ => L v)
      (((sc.differentiableAt (by simp)).hasFDerivAt.comp (coord z.1) (hasFDerivAt_prodMk_left (coord z.1) z.2)).fderiv)
  exact (diffCoord b ex).sub (diffCoord a ey)

theorem positive_on_closed {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    {S : ChordExtension.Family} {r : Region}
    (pos : ∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S) {z : Space}
    (hz : z∈closure (lensSet (bottomGraph p.m p.d p.α p.θ))) (t : ℝ) : 0<atInput (z 0) (z 1) t S :=
  pos _ _ t (fun _ => closed_lens_coordinates g.smooth_bottom.continuousOn hz)

/-- The standard planar volume in the product-coordinate chart is exactly
the volume on the physical plane used by the energy-band estimates. -/
theorem area_coordinates (a b S : ChordExtension.Family) (t : ℝ) (U : Set Space) :
    (∫ z in coord.symm ⁻¹' U, (cartesianForm a b S t).curl z)=∫ z in U, curlDensity a b S (z,t) := by
  let F : XY ≃ᵐ Space := MeasurableEquiv.finTwoArrow.symm
  have mp := (volume_preserving_finTwoArrow ℝ).symm
  exact mp.setIntegral_preimage_emb F.measurableEmbedding (fun z => curlDensity a b S (z,t)) U

end Waterdrop.Lens.ChordExtension
