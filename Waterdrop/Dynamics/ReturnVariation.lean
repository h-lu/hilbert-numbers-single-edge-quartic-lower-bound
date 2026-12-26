module

public import Waterdrop.Dynamics.CompactFlights
public import Waterdrop.Dynamics.PositiveVariation
public import Waterdrop.Analysis.NormalizedDisplacement

@[expose] public section

/-! Physical energy, ordinary first-return time, and compact-uniform
convergence of the normalized return displacement in absolute energy. -/

noncomputable section
namespace Waterdrop.Lens
open Set Filter Function Hilbert16Target PlaneCurvature PlanarDynamics QuarticCompanion
open scoped Topology ContDiff

/-- Actual final energy at the least positive section hit of the canonical
solution starting at absolute energy h. -/
def EnergyGeometry.energyReturn {p : Parameters} {c : Space} (g : EnergyGeometry p c) (A : Waterdrop.Family)
    (W : EnergyWindow (atPoint p.H c)) (ε h : ℝ) : ℝ :=
  let path := solutionValue (fieldValue (A.field ε)) (levelPath p c h 0)
  atPoint A.H (path (firstReturnTime path (g.signedSection W).image))

namespace SectionReturns
variable {p : Parameters} {c : Space} {g : EnergyGeometry p c} {A : Waterdrop.Family}
variable {W : EnergyWindow (atPoint p.H c)} (R : SectionReturns g A W)

def energies : Set ℝ := (fun h => h-W.middle) ⁻¹' R.labels

theorem open_energies : IsOpen R.energies := R.open_labels.preimage (continuous_id.sub continuous_const)

def normalized (q : ℝ×ℝ) : ℝ :=
  ∫ t in 0..R.time q, atPoint A.ratePoly (R.flow (q,t))

theorem smooth_normalized : ContDiffOn ℝ 1 R.normalized (Ioo (-R.δ) R.δ ×ˢ R.labels) := by
  let Ω := {z : (ℝ×ℝ)×ℝ | ContDiffAt ℝ 1 R.flow z}
  apply A.regular_normalized_integral (V:=Ω) (isOpen_Ioo.prod R.open_labels)
    (fun _ hz => hz.contDiffWithinAt) R.time_regular
  intro q hq u hu
  have time := ((R.signed _ hq.1).first _ hq.2).positive.le
  exact (R.flight q hq _ ⟨mul_nonneg hu.1 time,mul_le_of_le_one_left time hu.2⟩).1

theorem normalized_reference {s : ℝ} (hs : s∈R.labels) :
    R.normalized (0,s)=orbitVariation A p c (W.middle+s) := by
  obtain ⟨time,agree⟩ := R.reference s hs
  unfold normalized orbitVariation
  rw [← time]
  apply intervalIntegral.integral_congr
  intro t ht
  have pos := ((R.signed _ R.zero_mem).first s hs).positive.le
  exact congrArg (atPoint A.ratePoly) (agree (uIcc_of_le pos ▸ ht))

theorem endpoint_energy (energy : A.H=p.H) {q : ℝ×ℝ} (hq : q∈Ioo (-R.δ) R.δ ×ˢ R.labels) :
    atPoint A.H (R.flow (q,R.time q))=W.middle+q.2+q.1*R.normalized q := by
  have ret := R.signed _ hq.1
  have first := ret.first _ hq.2
  have delta := A.flight_displacement first.positive.le (ret.solves _ hq.2)
  change atPoint A.H (R.flow (q,R.time q))-atPoint A.H (R.flow (q,0))=q.1*R.normalized q at delta
  have init := ret.starts _ hq.2
  have start : atPoint A.H (R.flow (q,0))=W.middle+q.2 := by
    rw [init,energy]
    exact g.section_energy W (ret.input_range hq.2)
  linarith

theorem signed_displacement (energy : A.H=p.H) {ε : ℝ} (he : ε∈Ioo (-R.δ) R.δ) :
    EqOn (fun s => (g.signedSection W).coordinate (R.flow ((ε,s),R.time (ε,s))))
      (fun s => s+ε*R.normalized (ε,s)) R.labels := by
  intro s hs
  change atPoint p.H _-W.middle=s+ε*_
  have eqn := R.endpoint_energy energy (q:=(ε,s)) ⟨he,hs⟩
  rw [show atPoint p.H (R.flow ((ε,s),R.time (ε,s)))=atPoint A.H _ from
    congrArg (fun P => atPoint P (R.flow ((ε,s),R.time (ε,s)))) energy.symm,eqn]
  dsimp only
  ring

theorem energy_return_eq (energy : A.H=p.H) {ε h : ℝ} (he : ε∈Ioo (-R.δ) R.δ) (hh : h∈R.energies) :
    g.energyReturn A W ε h=h+ε*R.normalized (ε,h-W.middle) := by
  let q := (ε,h-W.middle)
  have hq : q∈Ioo (-R.δ) R.δ ×ˢ R.labels := ⟨he,hh⟩
  have start : sectionPoint (p:=p) (c:=c) W q.2=levelPath p c h 0 := by
    simp [q,sectionPoint]
  dsimp only [EnergyGeometry.energyReturn]
  rw [← start]
  let path := solutionValue (fieldValue (A.field q.1)) (sectionPoint (p:=p) (c:=c) W q.2)
  change atPoint A.H (path (firstReturnTime path (g.signedSection W).image))=_
  have atEnd : path (R.time q)=R.flow (q,R.time q) :=
    R.canonical hq ⟨((R.signed _ he).first _ hh).positive.le,le_rfl⟩
  rw [(R.canonical_hit hq).firstReturnTime_eq,atEnd,R.endpoint_energy energy hq]
  simp [q]

/-- One common right-hand parameter limit on the whole compact energy
set for the quotient of the deterministic energy return and its energy
derivative, including both endpoints of every component interval. -/
theorem uniform_first_variation (energy : A.H=p.H) {K : Set ℝ} (compact : IsCompact K) (inside : K⊆R.energies) :
    TendstoUniformlyOn (fun ε h => (g.energyReturn A W ε h-h)/ε) (orbitVariation A p c) (𝓝[>] 0) K ∧
    TendstoUniformlyOn (fun ε => deriv (fun h => (g.energyReturn A W ε h-h)/ε))
      (deriv (orbitVariation A p c)) (𝓝[>] 0) K := by
  let arg := fun q : ℝ×ℝ => (q.1,q.2-W.middle)
  have sm : ContDiff ℝ 1 arg := contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  apply uniform_normalized_displacement (G:=R.normalized ∘ arg) compact inside R.open_energies R.positive
  · intro h hh
    exact (R.smooth_normalized.contDiffAt ((isOpen_Ioo.prod R.open_labels).mem_nhds
      (show arg (0,h)∈_ from ⟨R.zero_mem,inside hh⟩))).comp (0,h) sm.contDiffAt
  · intro ε he h hh
    exact R.energy_return_eq energy ⟨(neg_lt_zero.mpr R.positive).trans he.1,he.2⟩ hh
  · intro h hh
    simpa [arg] using R.normalized_reference (s:=h-W.middle) hh

end SectionReturns
end Waterdrop.Lens
