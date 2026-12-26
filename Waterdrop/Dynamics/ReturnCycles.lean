module

public import Waterdrop.Dynamics.FlightBands

@[expose] public section

/-! Simultaneous fixed labels of the physical first return. The paths,
multipliers and limiting images are calculated on the common energy section. -/

noncomputable section
namespace Waterdrop.Lens.SectionReturns
open Set Filter Function Hilbert16Target PlaneCurvature PlanarDynamics QuarticCompanion
open scoped Topology ContDiff

variable {p : Parameters} {c : Space} {g : EnergyGeometry p c} {A : Waterdrop.Family}
variable {W : EnergyWindow (atPoint p.H c)} (R : SectionReturns g A W)

def signedMap (ε s : ℝ) := (g.signedSection W).coordinate (R.flow ((ε,s),R.time (ε,s)))

/-- Signed labels correspond to the absolute energies W.middle + label.
The limit, genuine nonunit returns and disjoint identifying brackets use
one fixed choice of branches over the common positive parameter interval. -/
structure CycleBranches {ι : Type*} (e left right : ι→ℝ) (q : ι→ℝ→ℝ) (δ : ℚ) : Prop where
  threshold : 0<δ ∧ (δ:ℝ)<R.δ
  initial : ∀ i, W.middle+q i 0=e i ∧ ContDiffAt ℝ 1 (q i) 0
  limit : ∀ i, Tendsto (fun ε => Metric.hausdorffDist (R.turnImage ε (q i ε))
    (energyOval A (bottomGraph p.m p.d p.α p.θ) (e i))) (𝓝[>] 0) (𝓝 0)
  images : ∀ ε∈Ioo (0:ℝ) (δ:ℝ), Injective (fun i => R.turnImage ε (q i ε))
  bands : ∀ ε∈Ioo (0:ℝ) (δ:ℝ), ∀ i z, z∈R.turnImage ε (q i ε) →
    z∈lensSet (bottomGraph p.m p.d p.α p.θ) ∧ atPoint p.H z∈Ioo (left i) (right i) ∧
      0<PolarBoundary.area (z-c) (fieldValue (A.field ε) z)
  fixed : ∀ ε∈Ioo (0:ℝ) (δ:ℝ), ∀ i, q i ε∈R.labels ∧ R.signedMap ε (q i ε)=q i ε
  returns : ∀ ε∈Ioo (0:ℝ) (δ:ℝ), ∀ i,
    W.middle+q i ε∈Ioo (left i) (right i) ∧ g.energyReturn A W ε (W.middle+q i ε)=W.middle+q i ε ∧
    0<deriv (R.signedMap ε) (q i ε) ∧ deriv (R.signedMap ε) (q i ε)≠1 ∧
    HyperbolicReturn (A.field ε) (R.turnImage ε (q i ε))

theorem hyperbolic_branches {ι : Type*} [Finite ι] {e left right : ι→ℝ} (energy : A.H=p.H)
    (speed : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z)
    (inj : Injective e) (inside : ∀ i, e i∈R.energies) (bracket : ∀ i, e i∈Ioo (left i) (right i))
    (roots : ∀ i, orbitVariation A p c (e i)=0 ∧ deriv (orbitVariation A p c) (e i)≠0)
    {cap : ℝ} (cp : 0<cap) :
    ∃ (q : ι→ℝ→ℝ) (δ : ℚ), (δ:ℝ)<cap ∧ R.CycleBranches e left right q δ := by
  let s := fun i => e i-W.middle
  let S := g.signedSection W
  have hs (i) : s i∈R.labels := inside i
  have center (i) : W.middle+s i=e i := by simp [s]
  have si : Injective s := fun i j eq => inj (by dsimp [s] at eq; linarith)
  have joint (i) : ContDiffAt ℝ 1 R.normalized (0,s i) :=
    R.smooth_normalized.contDiffAt ((isOpen_Ioo.prod R.open_labels).mem_nhds ⟨R.zero_mem,hs i⟩)
  have zero (i) : R.normalized (0,s i)=0 := by rw [R.normalized_reference (hs i),center,(roots i).1]
  have simple (i) : deriv (fun u => R.normalized (0,u)) (s i)≠0 := by
    have base : (fun u => R.normalized (0,u)) =ᶠ[𝓝 (s i)] (fun u => orbitVariation A p c (W.middle+u)) :=
      Filter.eventuallyEq_of_mem (R.open_labels.mem_nhds (hs i)) (fun _ hu => R.normalized_reference hu)
    rw [base.deriv_eq,deriv_comp_const_add,center]
    exact (roots i).2
  have smoothSlice {ε : ℝ} (he : ε∈Ioo (-R.δ) R.δ) :
      ContDiffOn ℝ 1 (fun u => R.normalized (ε,u)) R.labels :=
    R.smooth_normalized.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => ⟨he,hx⟩)
  have small : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε∈Ioo (-R.δ) R.δ :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds R.zero_mem)
  obtain ⟨q,η,ηp,initial,cycles⟩ := labeled_hyperbolicCycles_tendsto_reference A.field S
    (fun _ => R.labels) R.flow R.time R.normalized s si joint zero simple
    (fun i => (continuousAt_snd (p := ((0:ℝ),s i))).tendsto (R.open_labels.mem_nhds (hs i)))
    (fun i => (R.time_regular.continuousOn.continuousAt
      ((isOpen_Ioo.prod R.open_labels).mem_nhds ⟨R.zero_mem,hs i⟩)))
    (fun i => ((R.signed _ R.zero_mem).first _ (hs i)).positive)
    (fun i t ht => (R.flight _ ⟨R.zero_mem,hs i⟩ t ht).1.continuousAt)
    (small.mono fun ε he => ⟨R.signed ε he,smoothSlice he,R.signed_displacement energy he⟩)
  have localControl (i) : ∀ᶠ ε in 𝓝 (0:ℝ), q i ε∈R.labels ∧ W.middle+q i ε∈Ioo (left i) (right i) ∧
      deriv (fun u => R.normalized (ε,u)) (q i ε)≠0 ∧ 0<1+ε*deriv (fun u => R.normalized (ε,u)) (q i ε) := by
    have lab : Tendsto (q i) (𝓝 0) (𝓝 (s i)) := (initial i).1 ▸ (initial i).2.1.continuousAt.tendsto
    have graph := (tendsto_id (x:=𝓝 (0:ℝ))).prodMk_nhds lab
    have slopes := (CompactBranch.continuousAt_input_deriv (joint i)).tendsto.comp graph
    have orient : Tendsto (fun ε : ℝ => 1+ε*deriv (fun u => R.normalized (ε,u)) (q i ε)) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_id.mul slopes)
    have loc : Tendsto (fun ε => W.middle+q i ε) (𝓝 0) (𝓝 (e i)) := (center i) ▸ tendsto_const_nhds.add lab
    have mem : ∀ᶠ ε in 𝓝 0, q i ε∈R.labels := lab (R.open_labels.mem_nhds (hs i))
    have bracketed : ∀ᶠ ε in 𝓝 0, W.middle+q i ε∈Ioo (left i) (right i) := loc (isOpen_Ioo.mem_nhds (bracket i))
    exact mem.and (bracketed.and ((slopes.eventually_ne (simple i)).and (orient (lt_mem_nhds zero_lt_one))))
  have tubes (i) : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ z∈R.turnImage ε (q i ε),
      z∈lensSet (bottomGraph p.m p.d p.α p.θ) ∧ atPoint p.H z∈Ioo (left i) (right i) ∧
        0<PolarBoundary.area (z-c) (fieldValue (A.field ε) z) := by
    have lab : Tendsto (q i) (𝓝 0) (𝓝 (s i)) := (initial i).1 ▸ (initial i).2.1.continuousAt.tendsto
    exact (tendsto_id.prodMk_nhds lab) (R.in_energy_band (hs i) ((center i).symm ▸ bracket i) energy speed)
  have all := ((eventually_all.mpr localControl).and (eventually_all.mpr tubes)).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨d,dp,bounds⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp all
  obtain ⟨δ,pos,cut⟩ := exists_rat_btwn (lt_min cp (lt_min dp (lt_min ηp R.positive)))
  obtain ⟨low,short⟩ := lt_min_iff.mp cut
  obtain ⟨toD,short⟩ := lt_min_iff.mp short
  obtain ⟨toη,toR⟩ := lt_min_iff.mp short
  refine ⟨q,δ,low,⟨⟨by exact_mod_cast pos,toR⟩,fun i => ⟨(initial i).1 ▸ center i,(initial i).2.1⟩,?_,?_,?_,?_,?_⟩⟩
  · intro i
    have ref : R.turnImage 0 (s i)=energyOval A (bottomGraph p.m p.d p.α p.θ) (e i) := by
      rw [R.reference_image energy speed (hs i),center]
    rw [← ref]
    exact (initial i).2.2
  · intro ε he
    exact (cycles ε ⟨he.1,he.2.trans toη⟩).2.1
  · exact fun ε he => (bounds ⟨he.1,he.2.trans toD⟩).2
  · intro ε he i
    exact ⟨((bounds ⟨he.1,he.2.trans toD⟩).1 i).1,((cycles ε ⟨he.1,he.2.trans toη⟩).2.2 i).1⟩
  · intro ε he i
    obtain ⟨mem,loc,nz,orient⟩ := (bounds ⟨he.1,he.2.trans toD⟩).1 i
    have interval : ε∈Ioo (-R.δ) R.δ := ⟨(neg_lt_zero.mpr R.positive).trans he.1,he.2.trans toR⟩
    obtain ⟨fixed,mult,_⟩ := (cycles ε ⟨he.1,he.2.trans toη⟩).2.2 i
    have affine := R.signed_displacement energy interval mem
    have fixEnergy : g.energyReturn A W ε (W.middle+q i ε)=W.middle+q i ε := by
      rw [R.energy_return_eq energy interval (by change _-W.middle∈R.labels; simpa using mem)]
      simp only [add_sub_cancel_left]
      change _=q i ε+ε*R.normalized (ε,q i ε) at affine
      linarith
    have posMult : 0<deriv (R.signedMap ε) (q i ε) := mult.trans_gt orient
    have nonunit : deriv (R.signedMap ε) (q i ε)≠1 := by
      rw [show deriv (R.signedMap ε) (q i ε)=_ from mult]
      exact fun eq => mul_ne_zero he.1.ne' nz (by linarith)
    exact ⟨loc,fixEnergy,posMult,nonunit,S,R.labels,(fun s t => R.flow ((ε,s),t)),(fun s => R.time (ε,s)),q i ε,
      R.signed ε interval,mem,fixed,(abs_of_pos posMult).trans_ne nonunit,rfl⟩

end Waterdrop.Lens.SectionReturns
