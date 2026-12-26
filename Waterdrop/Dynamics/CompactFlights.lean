module

public import Waterdrop.Dynamics.CompactSection

@[expose] public section

/-! The deterministic first positive hits of the perturbed polynomial ODE
on one energy section. The open input interval and parameter interval are
common to every reference energy in a prescribed compact set. -/

noncomputable section
namespace Waterdrop.Lens
open Set Filter Function Hilbert16Target PlaneCurvature PlanarDynamics QuarticCompanion
open scoped Topology ContDiff

/-- A common open family of physical hits for a signed section and its
reference trajectories. Both the time and the paths carry ODE regularity. -/
structure ReturnFlights (A : Waterdrop.Family) (S : Hilbert16.SeparatrixGap.SignedSection)
    (T : ℝ→ℝ) (γ : ℝ→ℝ→Space) where
  labels : Set ℝ
  open_labels : IsOpen labels
  δ : ℝ
  positive : 0<δ
  flow : (ℝ×ℝ)×ℝ → Space
  time : ℝ×ℝ → ℝ
  time_regular : ContDiffOn ℝ 1 time (Ioo (-δ) δ ×ˢ labels)
  flight : ∀ q∈Ioo (-δ) δ ×ˢ labels, ∀ t∈Icc 0 (time q),
    ContDiffAt ℝ 1 flow (q,t) ∧
    HasDerivAt (fun u => flow (q,u)) (fieldValue (A.field q.1) (flow (q,t))) t
  signed : ∀ ε∈Ioo (-δ) δ, IsSignedReturn (A.field ε) S labels
    (fun s t => flow ((ε,s),t)) (fun s => time (ε,s))
  reference : ∀ s∈labels, time (0,s)=T s ∧
    EqOn (fun t => flow ((0,s),t)) (γ s) (Icc 0 (time (0,s)))

abbrev SectionReturns {p : Parameters} {c : Space} (g : EnergyGeometry p c) (A : Waterdrop.Family)
    (W : EnergyWindow (atPoint p.H c)) :=
  ReturnFlights A (g.signedSection W) (fun s => turnTime A p c (W.middle+s)) (sectionFlow (p:=p) (c:=c) A W)

theorem EnergyGeometry.compact_first_returns {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (A : Waterdrop.Family) (energy : A.H=p.H)
    (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z)
    {K : Set ℝ} (compact : IsCompact K) (regular : K⊆Ioo 0 (atPoint p.H c)) :
    ∃ (W : EnergyWindow (atPoint p.H c)) (R : SectionReturns g A W), ∀ h∈K, h-W.middle∈R.labels := by
  obtain ⟨W,V,b,bp,bw,wv,mid,cover⟩ := EnergyWindow.cover_compact (g.positive c g.center_mem) compact regular
  let L := Icc (-b) b
  let J := Ioo (-b) b
  have within (s : ℝ) (hs : s∈L) : s∈W.labels := ⟨by linarith [hs.1],hs.2.trans_lt bw⟩
  let S := g.signedSection W
  have cut (z : Space) (hz : z∈S.image) : sectionHeight c z=0 := sub_eq_zero.mpr ((g.section_image W z).mp hz).2.1.1
  have height : ContDiff ℝ 1 (sectionHeight c) :=
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1:Fin 2)).sub contDiff_const
  obtain ⟨U,G,φ,τ,op,zero,og,rect,ts,endpoint,ref,hit⟩ :=
    exists_firstReturn_of_compact_reference_solutions (fun ε => fieldValue (A.field ε)) A.smooth_field
      (sectionPoint (p:=p) (c:=c) W) S.image (sectionHeight c) height cut 0 L isCompact_Icc
      (fun s hs => (g.analytic_sectionPoint W (within s hs)).of_le (by simp))
      (fun s => turnTime A p c (W.middle+s)) (sectionFlow (p:=p) (c:=c) A W)
      (fun s hs => (g.signed_flight A energy speed W (within s hs)).2.1)
  have inU : ∀ᶠ ε in 𝓝 (0:ℝ), ε∈U := op.mem_nhds zero
  obtain ⟨δ,dp,small⟩ := Metric.mem_nhds_iff.mp
    (inU.and (g.uniform_section_transverse A energy speed W V mid wv))
  have ball {ε : ℝ} (he : ε∈Ioo (-δ) δ) : ε∈Metric.ball (0:ℝ) δ := by
    simpa [Metric.mem_ball,Real.dist_eq] using abs_lt.mpr he
  have domain : Ioo (-δ) δ ×ˢ J ⊆ G := fun q hq => rect ⟨(small (ball hq.1)).1,Ioo_subset_Icc_self hq.2⟩
  have slice {ε : ℝ} (he : ε∈Ioo (-δ) δ) : MapsTo (fun s => (ε,s)) J G := fun _ hs => domain ⟨he,hs⟩
  have inc (ε : ℝ) : ContDiff ℝ 1 (fun s : ℝ => (ε,s)) := contDiff_const.prodMk contDiff_id
  refine ⟨W,⟨J,isOpen_Ioo,δ,dp,φ,τ,ts.mono domain,fun q hq => (hit q (domain hq)).2.2.1,?_,?_⟩,cover⟩
  · intro ε he
    refine ⟨isOpen_Ioo,fun s hs => within s (Ioo_subset_Icc_self hs),(small (ball he)).2,
      ts.comp (inc ε).contDiffOn (slice he),endpoint.comp (inc ε).contDiffOn (slice he),?_,?_,?_⟩
    · exact fun s hs => (hit (ε,s) (slice he hs)).2.1
    · exact fun s hs => (hit (ε,s) (slice he hs)).1
    · exact fun s hs => (hit (ε,s) (slice he hs)).2.2.2
  · intro s hs
    obtain ⟨t,agree⟩ := ref s (Ioo_subset_Icc_self hs)
    exact ⟨t,t.symm ▸ agree⟩

namespace SectionReturns
variable {p : Parameters} {c : Space} {g : EnergyGeometry p c} {A : Waterdrop.Family} {W : EnergyWindow (atPoint p.H c)} (R : SectionReturns g A W)

theorem zero_mem : (0:ℝ)∈Ioo (-R.δ) R.δ := ⟨neg_lt_zero.mpr R.positive,R.positive⟩

/-- The hits agree with the unique solution of the given polynomial field
even at the endpoints of its moving closed flight. -/
theorem canonical {q : ℝ×ℝ} (hq : q∈Ioo (-R.δ) R.δ ×ˢ R.labels) :
    EqOn (solutionValue (fieldValue (A.field q.1)) (sectionPoint (p:=p) (c:=c) W q.2))
      (fun t => R.flow (q,t)) (Icc 0 (R.time q)) := by
  have ret := R.signed q.1 hq.1
  have smooth : ContDiff ℝ 1 (fieldValue (A.field q.1)) :=
    contDiff_pi.mpr fun i => (AnalyticOnNhd.eval_mvPolynomial (A.field q.1 i)).contDiff
  intro t ht
  exact solutionValue_eq_of_solution _ smooth _ _ ordConnected_Icc
    ⟨le_rfl,(ret.first q.2 hq.2).positive.le⟩ _ (ret.starts q.2 hq.2)
    (fun u hu => (R.flight _ hq u hu).2) ht

theorem canonical_hit {q : ℝ×ℝ} (hq : q∈Ioo (-R.δ) R.δ ×ˢ R.labels) :
    IsFirstReturn (solutionValue (fieldValue (A.field q.1)) (sectionPoint (p:=p) (c:=c) W q.2))
      (g.signedSection W).image (R.time q) := by
  have hit := (R.signed q.1 hq.1).first q.2 hq.2
  have eqn := R.canonical hq
  exact ⟨hit.positive,eqn ⟨le_rfl,hit.positive.le⟩ ▸ hit.starts,
    eqn ⟨hit.positive.le,le_rfl⟩ ▸ hit.returns,
    fun t ht => eqn (Ioo_subset_Icc_self ht) ▸ hit.avoids t ht⟩

end SectionReturns
end Waterdrop.Lens
