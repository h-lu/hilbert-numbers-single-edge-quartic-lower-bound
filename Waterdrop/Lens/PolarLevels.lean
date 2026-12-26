module

public import Waterdrop.Lens.CriticalLevels
public import Waterdrop.Analysis.ImplicitLevel
public import Waterdrop.Analysis.PolarTangent

@[expose] public section

/-! Polar coordinates on the full regular annulus of the deformed polynomial
Hamiltonian. The radius is analytic jointly in energy and angle. -/

noncomputable section
namespace Waterdrop
open Set Function Filter PlaneCurvature PolarBoundary ConvexLevels
open scoped ContDiff Topology

@[fun_prop] theorem smooth_atPoint (P : QPoly) : ContDiff ℝ ω (atPoint P) :=
  (AnalyticOnNhd.eval_mvPolynomial (toReal P)).contDiff

/-- The derivative along an arbitrary parametrized path reads the two
formal partials of the rational polynomial. -/
theorem atPoint_along {z : ℝ→Space} {v : Space} {t : ℝ} (P : QPoly) (d : HasDerivAt z v t) :
    HasDerivAt (fun u => atPoint P (z u))
      (atPoint (MvPolynomial.pderiv 0 P) (z t)*v 0+atPoint (MvPolynomial.pderiv 1 P) (z t)*v 1) t := by
  convert ((Hilbert16.evalPDeriv (toReal P) (z t)).1.comp_hasDerivAt t d) using 1
  · rfl
  · simp [atPoint,toReal,Fin.sum_univ_two,MvPolynomial.pderiv_map]

namespace Lens

def superlevel (p : Parameters) (h : ℝ) : Set Space :=
  above (lensSet (bottomGraph p.m p.d p.α p.θ)) (atPoint p.H) h

def levelRadius (p : Parameters) (c : Space) (h t : ℝ) := radius (superlevel p h) c t
def levelPath (p : Parameters) (c : Space) (h t : ℝ) := path (superlevel p h) c t

theorem EnergyGeometry.polar_domain {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) : Domain (superlevel p h) c :=
  ⟨g.open_lens.inter (isOpen_lt continuous_const (smooth_atPoint p.H).continuous),
    (g.levels h hh).1.convex_above,g.compact_closure.isBounded.subset (fun _ hz => subset_closure hz.1),
    g.center_mem,hh.2⟩

theorem EnergyGeometry.range_levelPath {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) :
    range (levelPath p c h)=level (lensSet (bottomGraph p.m p.d p.α p.θ)) (atPoint p.H) h :=
  (g.polar_domain hh).range_path.trans (g.levels _ hh).1.frontier_eq

theorem EnergyGeometry.on_level {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) (t : ℝ) :
    levelPath p c h t∈lensSet (bottomGraph p.m p.d p.α p.θ) ∧ atPoint p.H (levelPath p c h t)=h := by
  have m := mem_range_self (f := levelPath p c h) t
  rw [g.range_levelPath hh] at m
  exact m

theorem EnergyGeometry.radial_derivative_neg {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) (t : ℝ) :
    atPoint (MvPolynomial.pderiv 0 p.H) (levelPath p c h t)*direction t 0+
      atPoint (MvPolynomial.pderiv 1 p.H) (levelPath p c h t)*direction t 1<0 := by
  let z := levelPath p c h t
  let r := levelRadius p c h t
  have loc := g.on_level hh t
  have ne : z≠c := fun eq => hh.2.ne (loc.2.symm.trans (congrArg (atPoint p.H) eq))
  have grad := g.inward z loc.1 ne
  have pos := (g.polar_domain hh).radius_pos t
  have coord (i : Fin 2) : c i-z i= -(r*direction t i) := by
    change c i-(c i+r*direction t i)=_
    ring
  rw [coord,coord] at grad
  apply neg_of_mul_neg_right (a := r) _ pos.le
  linarith only [show -(r*(atPoint (MvPolynomial.pderiv 0 p.H) z*direction t 0+
      atPoint (MvPolynomial.pderiv 1 p.H) z*direction t 1)) =
      atPoint (MvPolynomial.pderiv 0 p.H) z* -(r*direction t 0)+
      atPoint (MvPolynomial.pderiv 1 p.H) z* -(r*direction t 1) by ring,grad]

/-- Selection by the convex boundary makes the implicit analytic root the
same radius at every nearby regular energy and angle. -/
theorem EnergyGeometry.analytic_radius {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    {h t : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) : ContDiffAt ℝ ω (Function.uncurry (levelRadius p c)) (h,t) := by
  let Ω := lensSet (bottomGraph p.m p.d p.α p.θ)
  let r := levelRadius p c h t
  let Z := fun q : (ℝ × ℝ) × ℝ => place c q.1.2 q.2
  let F := fun q : (ℝ × ℝ) × ℝ => atPoint p.H (Z q)-q.1.1
  let V := {q : (ℝ × ℝ) × ℝ | q.1.1∈Ioo 0 (atPoint p.H c) ∧ 0<q.2 ∧ Z q∈Ω}
  have cz : ContDiff ℝ ω Z := by dsimp [Z,place]; fun_prop
  have sm : ContDiff ℝ ω F := ((smooth_atPoint p.H).comp cz).sub (contDiff_fst.comp contDiff_fst)
  have op : IsOpen V := ((isOpen_Ioo' (0:ℝ) (atPoint p.H c)).preimage (continuous_fst.comp continuous_fst)).inter
    (((isOpen_Ioi' (0:ℝ)).preimage continuous_snd).inter (g.open_lens.preimage cz.continuous))
  have loc := g.on_level hh t
  have sol : F ((h,t),r)=0 := sub_eq_zero.mpr loc.2
  have line := (atPoint_ray p.H c (direction t) r).sub_const h
  apply ImplicitLevel.smooth_root sm.contDiffAt sol line (g.radial_derivative_neg hh t).ne op
    (show ((h,t),r)∈V from ⟨hh,(g.polar_domain hh).radius_pos t,loc.1⟩)
  intro q hq eq
  have mem : Z q∈level Ω (atPoint p.H) q.1.1 := ⟨hq.2.2,sub_eq_zero.mp eq⟩
  rw [← (g.levels _ hq.1).1.frontier_eq] at mem
  exact ((g.polar_domain hq.1).on_ray q.1.2 hq.2.1.le).1 mem

theorem EnergyGeometry.analytic_path {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    {h t : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) : ContDiffAt ℝ ω (Function.uncurry (levelPath p c)) (h,t) :=
  contDiffAt_const.add ((g.analytic_radius hh).smul (smooth_direction.contDiffAt.comp (h,t) contDiffAt_snd))

theorem EnergyGeometry.angle_derivative {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) (t : ℝ) :
    HasDerivAt (levelPath p c h) (deriv (levelPath p c h) t) t :=
  ((g.analytic_path hh).comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp) |>.hasDerivAt

theorem EnergyGeometry.angle_area {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) (t : ℝ) :
    area (levelPath p c h t-c) (deriv (levelPath p c h) t)=squareRadius (levelPath p c h t-c) := by
  have dr : HasDerivAt (levelRadius p c h) (deriv (levelRadius p c h) t) t :=
    (((g.analytic_radius hh).comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
  have dp := (place_derivative c dr).deriv
  change area (place c t (levelRadius p c h t)-c) (deriv (fun u => place c u (levelRadius p c h u)) t)=_
  rw [dp,place_area]
  exact (place_square c t _).symm

end Lens
end Waterdrop
