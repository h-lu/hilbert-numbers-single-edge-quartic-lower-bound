module

public import Waterdrop.Dynamics.CorrectionBrackets
public import Waterdrop.Dynamics.CorrectionDegree
public import Waterdrop.Analysis.LocalBrackets

@[expose] public section

/-! The two Appendix E choices for one fixed rational family. The common
parameter interval here controls component degrees and common factors of
the equilibrium equations. -/

noncomputable section
namespace Waterdrop
open Set Function Hilbert16Target PlanarDynamics PlaneCurvature Lens

/-- Physical zeros and algebraic properties of the same corrected
perturbation on the signed energy brackets of the original numerator. -/
structure CorrectedLevels {ι : Type*} (r : Region) (p : Lens.Parameters) (c : Space) (A F : Waterdrop.Family)
    {e : ι→ℝ} (B : SignedBrackets (orbitVariation A p c) 0 (atPoint p.H c) e) : Prop where
  unperturbed : F.field 0=A.field 0
  speed : SpeedPositive F r (bottomGraph p.m p.d p.α p.θ)
  periods : PeriodLens F (bottomGraph p.m p.d p.α p.θ) c
  errors : ∀ i h, h∈Icc (B.left i) (B.right i) →
    |orbitVariation F p c h-orbitVariation A p c h|<B.margin/2 ∧
    |deriv (orbitVariation F p c) h-deriv (orbitVariation A p c) h|<B.margin/2
  roots : ∃ q : ι→ℝ, (∀ i, q i∈Ioo (B.left i) (B.right i)) ∧ VariationLevels F p c q
  plane_roots : r=.plane → VariationLevels F p c e
  rate : F.ratePoly≠0
  numerator : r=.closedLens → complexify F.U≠0 ∧ IsRelPrime (complexify F.U) (complexify F.V)
  exceptional : r=.closedLens → {ε : ℝ | ¬IsRelPrime (F.complexField ε 0) (F.complexField ε 1)}.Finite
  algebraic_interval : ∃ d>0, ∀ ε∈Ioo 0 d,
    (∀ j, (F.field ε j).totalDegree=max (F.drift j).totalDegree (F.perturbation j).totalDegree) ∧
    (r=.closedLens → IsRelPrime (F.complexField ε 0) (F.complexField ε 1))

theorem CorrectedLevels.signed_margin {ι : Type*} {r : Region} {p : Lens.Parameters} {c : Space}
    {A F : Waterdrop.Family} {e : ι→ℝ} {B : SignedBrackets (orbitVariation A p c) 0 (atPoint p.H c) e}
    (data : CorrectedLevels r p c A F B) :
    ∃ C : SignedBrackets (orbitVariation F p c) 0 (atPoint p.H c) e,
      C.left=B.left ∧ C.right=B.right ∧ C.sign=B.sign ∧ C.margin=B.margin/2 :=
  bracket_half_margin (g := orbitVariation F p c) B data.errors

/-- The power coefficient can exceed any prescribed bound. After it is
fixed one pair of rational constant shifts fits any positive tolerance and
works on every original bracket. Both constants are zero in the plane case. -/
theorem Lens.EnergyGeometry.appendix_correction {p : Lens.Parameters} {c : Space} (g : EnergyGeometry p c)
    (D : ℕ) (r : Region) (A : Waterdrop.Family) (energy : A.H=p.H) (sp : SpeedPositive A r (bottomGraph p.m p.d p.α p.θ))
    {ι : Type*} [Finite ι] [Nonempty ι] {e : ι→ℝ} (lev : VariationLevels A p c e)
    (B : SignedBrackets (orbitVariation A p c) 0 (atPoint p.H c) e) (L : ℚ) :
    ∃ k>max 0 L, ∀ η>0, ∃ s t : ℚ, |(s:ℝ)|<η ∧ |(t:ℝ)|<η ∧
      (r=.plane → s=0 ∧ t=0) ∧ (r=.closedLens → 0<s ∧ 0<t) ∧
      let F := A.appendixFamily D p.m r k s t
      (∀ j, (F.perturbation j).totalDegree=if r=.closedLens ∧ D%2=0 then (A.perturbation j).totalDegree
        else max (A.perturbation j).totalDegree (A.S.totalDegree+Family.correctionOrder D p.m)) ∧
      CorrectedLevels r p c A F B := by
  let n := Family.correctionOrder D p.m
  have positive (z : Space) (hz : z∈lensSet (bottomGraph p.m p.d p.α p.θ)) := sp.on_closure z (subset_closure hz)
  have sn : A.S≠0 := by
    intro eq
    have v := positive c g.center_mem
    simp [eq,atPoint,toReal] at v
  obtain ⟨k,kp,degrees⟩ := A.appendix_degrees sn D p.m r L
  let b := Family.powerCoefficient D r k
  let P := A.powerCorrection n b
  obtain ⟨δ,dp,valid⟩ := g.corrected_brackets A energy positive B
  refine ⟨k,kp,?_⟩
  intro η ep
  have small := lt_min dp ep
  have shifts : ∃ s t : ℚ, |(s:ℝ)| < min δ η ∧ |(t:ℝ)| < min δ η ∧ (r=.plane → s=0 ∧ t=0) ∧
      (r=.closedLens → 0<s ∧ 0<t ∧ complexify (P.translate s t).U≠0 ∧
        IsRelPrime (complexify (P.translate s t).U) (complexify (P.translate s t).V)) := by
    by_cases closed : r=.closedLens
    · obtain ⟨s,t,ps,ss,pt,st,nx,rel⟩ := P.coprime_translations small
      exact ⟨s,t,by simpa only [abs_of_pos ps] using ss,by simpa only [abs_of_pos pt] using st,by simp [closed],
        fun _ => ⟨by exact_mod_cast ps,by exact_mod_cast pt,nx,rel⟩⟩
    · exact ⟨0,0,by simpa using small,by simpa using small,fun _ => ⟨rfl,rfl⟩,fun impossible => (closed impossible).elim⟩
  obtain ⟨s,t,ss,st,plane,closed⟩ := shifts
  let F := A.appendixFamily D p.m r k s t
  obtain ⟨error,roots⟩ := valid n b s t (ss.trans_le (min_le_left ..)) (st.trans_le (min_le_left ..))
  obtain ⟨q,loc,levels⟩ := roots
  have rate : F.ratePoly≠0 := levels.rate_ne_zero
  have rel (hc : r=.closedLens) : IsRelPrime (complexify F.U) (complexify F.V) := (closed hc).2.2.2
  refine ⟨s,t,ss.trans_le (min_le_right ..),st.trans_le (min_le_right ..),plane,
    fun hc => ⟨(closed hc).1,(closed hc).2.1⟩,degrees s t,Family.field_zero_congr rfl rfl,sp,
    g.periodLens F energy positive,error,⟨q,loc,levels⟩,?_,rate,fun hc => (closed hc).2.2,
    fun hc => F.exceptional_parameters sn rate (rel hc),?_⟩
  · intro hp
    obtain ⟨sx,ty⟩ := plane hp
    simpa only [F,Family.appendixFamily,sx,ty,Family.translate_zero] using g.power_levels A energy positive lev n b
  · obtain ⟨d,dd,deg⟩ := F.field_degrees_near_zero
    by_cases hc : r=.closedLens
    · obtain ⟨u,up,factors⟩ := F.small_coprime_fields sn rate (rel hc)
      exact ⟨min d u,lt_min dd up,fun ε hε => ⟨deg ε ⟨hε.1,hε.2.trans_le (min_le_left ..)⟩,
        fun _ => factors ε ⟨hε.1,hε.2.trans_le (min_le_right ..)⟩⟩⟩
    · exact ⟨d,dd,fun ε hε => ⟨deg ε hε,fun impossible => (hc impossible).elim⟩⟩

end Waterdrop
