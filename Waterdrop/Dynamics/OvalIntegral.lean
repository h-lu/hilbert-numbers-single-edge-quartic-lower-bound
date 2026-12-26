module

public import Waterdrop.Dynamics.SignedFlight
public import Waterdrop.Analysis.SmoothPeriodIntegral

@[expose] public section

/-! The positive-energy integral of the paper on the actual counterclockwise
oval. The independent input is retained until the physical substitution. -/

noncomputable section
namespace Waterdrop.Lens.ChordExtension
open Set Function Hilbert16Target PlaneCurvature
open scoped ContDiff Topology

/-- The independent-input one-form of the paper on a tangent vector. -/
def ovalForm (a b S : ChordExtension.Family) (u : ℝ) (z dz : Space) :=
  (atInput (z 0) (z 1) u a*dz 0+atInput (z 0) (z 1) u b*dz 1)/atInput (z 0) (z 1) u S

def ovalIntegral (p : Parameters) (c : Space) (a b S : ChordExtension.Family) (h u : ℝ) :=
  ∫ t in 0..2*Real.pi, ovalForm a b S u (levelPath p c h t) (deriv (levelPath p c h) t)

/-- Joint polynomial dependence of a chord-extension block on location and input. -/
theorem analytic_input {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {z : P→Space} {u : P→ℝ} {q : P} (sz : ContDiffAt ℝ ω z q) (su : ContDiffAt ℝ ω u q)
    (Q : ChordExtension.Family) : ContDiffAt ℝ ω (fun x => atInput (z x 0) (z x 1) (u x) Q) q := by
  induction Q using Polynomial.induction_on' with
  | add A B sa sb => simpa only [map_add] using sa.add sb
  | monomial n a =>
    have coeff := (smooth_atPoint a).contDiffAt.comp q sz
    simpa only [atInput, Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,Function.comp_def,atPoint_eq_point] using coeff.mul (su.pow n)

/-- At a regular positive energy, nonvanishing on just that one oval suffices
for joint interior smoothness in the independent variables (energy,input). -/
theorem smooth_ovalIntegral {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (a b S : ChordExtension.Family) {h u : ℝ} (hh : h∈Ioo 0 (atPoint p.H c))
    (den : ∀ t∈uIcc 0 (2*Real.pi), let z := levelPath p c h t; atInput (z 0) (z 1) u S≠0) :
    ContDiffAt ℝ ∞ (Function.uncurry (ovalIntegral p c a b S)) (h,u) := by
  apply SmoothPeriodIntegral.smooth_integral (f := fun (x : ℝ×ℝ) t =>
    ovalForm a b S x.2 (levelPath p c x.1 t) (deriv (levelPath p c x.1) t))
  intro t ht
  let atAngle := fun x : (ℝ×ℝ)×ℝ => (x.1.1,x.2)
  let q := ((h,u),t)
  have arg : ContDiffAt ℝ ω atAngle q := (contDiffAt_fst.comp q contDiffAt_fst).prodMk contDiffAt_snd
  have su : ContDiffAt ℝ ω (fun x : (ℝ×ℝ)×ℝ => x.1.2) q := contDiffAt_snd.comp q contDiffAt_fst
  have path := g.analytic_path (t := t) hh
  have sz := path.comp (f := atAngle) q arg
  have sv := (SmoothPeriodIntegral.analytic_tangent path).comp (f := atAngle) q arg
  exact (((analytic_input sz su a).mul (contDiffAt_pi.mp sv 0)).add
    ((analytic_input sz su b).mul (contDiffAt_pi.mp sv 1))).div (analytic_input sz su S) (den t ht)

/-- With the paper's energy substitution the time-integral density on the
physical solution is exactly the one-form density in the positive orientation. -/
theorem physical_density {p : Parameters} {c : Space} (g : EnergyGeometry p c) (σ : ℚ)
    (a b S : ChordExtension.Family)
    (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint (atEnergy p σ S) z)
    {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) (t : ℝ) :
    let A := energyFamily p σ a b S
    let z := levelPath p c h t
    atPoint A.ratePoly z/turnSpeed A p c h t=ovalForm a b S (h/(σ:ℝ)) z (deriv (levelPath p c h) t) := by
  intro A z
  let w := turnSpeed A p c h t
  let v := deriv (levelPath p c h) t
  have pos := speed z (g.on_level hh t).1
  have wp := g.turnSpeed_pos A rfl speed hh t
  have read (Q : ChordExtension.Family) : atPoint (atEnergy p σ Q) z=atInput (z 0) (z 1) (h/(σ:ℝ)) Q := by
    rw [read_atEnergy,(g.on_level hh t).2]
  have tangent := g.physical_tangent A rfl hh t
  have x : w*v 0=fieldValue (A.field 0) z 0 := congrFun tangent 0
  have y : w*v 1=fieldValue (A.field 0) z 1 := congrFun tangent 1
  have identity := A.energy_identity 0 z
  rw [← x,← y] at identity
  change atPoint (atEnergy p σ S) z*atPoint A.ratePoly z=atPoint (atEnergy p σ a) z*(w*v 0)-
    atPoint (-atEnergy p σ b) z*(w*v 1) at identity
  rw [show atPoint (-atEnergy p σ b) z= -atPoint (atEnergy p σ b) z by simp [atPoint,toReal]] at identity
  unfold ovalForm
  rw [← read S,← read a,← read b]
  apply (div_eq_div_iff wp.ne' pos.ne').2
  linear_combination identity

theorem physical_smooth_integral {p : Parameters} {c : Space} (g : EnergyGeometry p c) (σ : ℚ)
    (a b S : ChordExtension.Family)
    (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint (atEnergy p σ S) z)
    {h : ℝ} (hh : h∈Ioo 0 (atPoint p.H c)) :
    ContDiffAt ℝ ∞ (Function.uncurry (ovalIntegral p c a b S)) (h,h/(σ:ℝ)) := by
  apply smooth_ovalIntegral g a b S hh
  intro t _
  have pos := speed _ (g.on_level hh t).1
  rw [read_atEnergy,(g.on_level hh t).2] at pos
  exact pos.ne'

/-- The two evaluations entering the diagonal transfer: the physical boundary
functional at zero, and the oriented oval integral at a positive energy. -/
def energyIntegral (p : Parameters) (c : Space) (a b S : ChordExtension.Family) (q : ℝ×ℝ) :=
  if q.1=0 then Pencil.boundaryRead p a b S q.2 else ovalIntegral p c a b S q.1 q.2

@[simp] theorem energyIntegral_zero (p : Parameters) (c : Space) (a b S : ChordExtension.Family) (u : ℝ) :
    energyIntegral p c a b S (0,u)=Pencil.boundaryRead p a b S u := ite_eq_left rfl

theorem energyIntegral_regular (p : Parameters) (c : Space) (a b S : ChordExtension.Family) {h : ℝ}
    (hp : 0<h) (u : ℝ) : energyIntegral p c a b S (h,u)=ovalIntegral p c a b S h u := ite_eq_right hp.ne'

/-- Independent-input positivity from the rational selection gives smoothness on
the whole open energy strip, with every real input allowed. -/
theorem smooth_energyIntegral {p : Parameters} {c : Space} (g : EnergyGeometry p c) {r : Region}
    (a b S : ChordExtension.Family)
    (positive : ∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S) :
    ContDiffOn ℝ ∞ (energyIntegral p c a b S) (Ioo 0 (atPoint p.H c) ×ˢ (univ : Set ℝ)) := by
  intro q hq
  have den (t : ℝ) : let z := levelPath p c q.1 t; atInput (z 0) (z 1) q.2 S≠0 := by
    let z := levelPath p c q.1 t
    have hz := (g.on_level hq.1 t).1
    exact (positive (z 0) (z 1) q.2 (fun _ => ⟨Ioo_subset_Icc_self hz.1,hz.2.1.le,hz.2.2.le⟩)).ne'
  apply ContDiffAt.contDiffWithinAt
  apply (smooth_ovalIntegral g a b S hq.1 (fun t _ => den t)).congr_of_eventuallyEq
  filter_upwards [((isOpen_Ioi (a := (0:ℝ))).preimage (continuous_fst (Y := ℝ))).mem_nhds (x := q) hq.1.1] with z hz
  exact energyIntegral_regular p c a b S hz z.2

end Waterdrop.Lens.ChordExtension
