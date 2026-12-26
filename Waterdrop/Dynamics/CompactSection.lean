module

public import Waterdrop.Dynamics.SignedFlight
public import Waterdrop.Analysis.CompactBranch

@[expose] public section

/-! A single regular radial section for a compact set of positive energies.
Its entire closed range lies inside a larger regular section, so the
transverse determinant persists uniformly on the full parameter range. -/

noncomputable section
namespace Waterdrop.Lens
open Set Filter Function Hilbert16Target PlaneCurvature PolarBoundary
open scoped Topology ContDiff

theorem EnergyWindow.cover_compact {H : ℝ} (pos : 0<H) {K : Set ℝ}
    (compact : IsCompact K) (regular : K⊆Ioo 0 H) :
    ∃ (W V : EnergyWindow H) (b : ℝ), 0<b ∧ b<W.width ∧ W.width<V.width ∧
      W.middle=V.middle ∧ ∀ h∈K, h-W.middle∈Ioo (-b) b := by
  let m := H/2
  have mp : 0 < m := half_pos pos
  let E := insert m K
  have cin : IsCompact E := compact.insert m
  obtain ⟨z,hz,maximal⟩ := cin.exists_isMaxOn (insert_nonempty m K)
    (show ContinuousOn (fun x : ℝ => |x-m|) E from (continuous_id.sub continuous_const).abs.continuousOn)
  have hzH : z∈Ioo 0 H := by
    rcases hz with eq|mem
    · exact eq ▸ ⟨mp,by dsimp [m]; linarith⟩
    · exact regular mem
  have room : |z-m| < m := abs_lt.mpr ⟨by linarith [hzH.1],by dsimp [m]; linarith [hzH.2]⟩
  obtain ⟨b,hb,bm⟩ := exists_between room
  obtain ⟨w,bw,wm⟩ := exists_between bm
  have bp : 0<b := (abs_nonneg _).trans_lt hb
  refine ⟨⟨m,w,bp.trans bw,by linarith,by dsimp [m] at wm ⊢; linarith⟩,
    ⟨m,m,mp,by linarith,by dsimp [m]; linarith⟩,b,bp,bw,wm,rfl,?_⟩
  intro h hk
  exact abs_lt.mp ((maximal (mem_insert_of_mem _ hk)).trans_lt hb)

theorem EnergyGeometry.uniform_section_transverse {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (A : Waterdrop.Family) (energy : A.H=p.H)
    (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z)
    (W V : EnergyWindow (atPoint p.H c)) (middle : W.middle=V.middle) (width : W.width<V.width) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ s∈W.labels,
      area (deriv (g.signedSection W).parametrization s) (fieldValue (A.field ε) (sectionPoint W s))≠0 := by
  have same : sectionPoint (p:=p) (c:=c) W=sectionPoint V := by
    unfold sectionPoint
    rw [middle]
  let d := fun q : ℝ×ℝ => area (deriv (sectionPoint V) q.2) (fieldValue (A.field q.1) (sectionPoint V q.2))
  have localSign : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ s∈Icc (-W.width) W.width, d (ε,s)≠0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have inside : s∈V.labels := ⟨by linarith [hs.1],hs.2.trans_lt width⟩
    have sm := g.analytic_sectionPoint V inside
    have dt : ContinuousAt (deriv (sectionPoint V)) s := by
      simpa only [fderiv_apply_one_eq_deriv] using (sm.continuousAt_fderiv (by simp)).clm_apply
        (continuousAt_const (y := (1:ℝ)))
    have tan : ContinuousAt (fun q : ℝ×ℝ => deriv (sectionPoint V) q.2) (0,s) := dt.comp (x := ((0:ℝ),s)) (f := fun q : ℝ×ℝ => q.2) continuousAt_snd
    have arg : ContinuousAt (fun q : ℝ×ℝ => (q.1, sectionPoint V q.2)) (0,s) :=
      continuousAt_fst.prodMk (sm.continuousAt.comp (x := ((0:ℝ),s)) (f := fun q : ℝ×ℝ => q.2) continuousAt_snd)
    have vec : ContinuousAt (fun q : ℝ×ℝ => fieldValue (A.field q.1) (sectionPoint V q.2)) (0,s) :=
      A.smooth_field.continuous.continuousAt.comp (f := fun q : ℝ×ℝ => (q.1,sectionPoint V q.2)) arg
    have cont : ContinuousAt d (0,s) := by
      apply ((continuous_apply 0).continuousAt.comp tan).mul ((continuous_apply 1).continuousAt.comp vec) |>.sub
      exact ((continuous_apply 1).continuousAt.comp tan).mul ((continuous_apply 0).continuousAt.comp vec)
    have nz : d (0,s)≠0 := (g.section_transversality A energy V inside).trans_ne
      (neg_ne_zero.mpr (speed _ (g.on_level (V.regular inside) 0).1).ne')
    exact cont.eventually_ne nz
  filter_upwards [localSign] with ε he s hs
  change area (deriv (sectionPoint W) s) (fieldValue (A.field ε) (sectionPoint W s))≠0
  rw [same]
  exact he s (Ioo_subset_Icc_self hs)

end Waterdrop.Lens
