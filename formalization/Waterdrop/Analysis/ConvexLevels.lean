module

public import Waterdrop.Analysis.PlaneSegments
public import PlanarDynamics.SphereComponents
public import PlanarDynamics.NestTransport

/-! Disk interiors and all points of the level set of a planar energy.
A positive weight may depend on position; strict concavity of the weighted
level difference gives both the regular-level topology and uniqueness of
a stationary point. -/

@[expose] public noncomputable section
namespace Waterdrop.ConvexLevels
open Set Metric Bornology PlaneCurvature
open scoped Topology

def above (Ω : Set Space) (H : Space → ℝ) (h : ℝ) := {z ∈ Ω | h < H z}
def level (Ω : Set Space) (H : Space → ℝ) (h : ℝ) := {z ∈ Ω | H z = h}

/-- A single ambient homeomorphism takes the entire boundary to the
ordinary complex unit circle and the open convex region to its open disk. -/
theorem disk_chart {U : Set Space} (ho : IsOpen U) (hc : Convex ℝ U)
    (hn : U.Nonempty) (hb : IsBounded U) :
    ∃ e : Space ≃ₜ ℂ, U=e ⁻¹' ball 0 1 ∧ frontier U=e ⁻¹' sphere 0 1 := by
  let L := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm
  let f := L.toHomeomorph
  have op := f.isOpenMap U ho
  have cv : Convex ℝ (f '' U) := hc.linear_image L.toLinearMap
  obtain ⟨g,gi,_,gf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall cv
    (op.interior_eq.symm ▸ hn.image f) ((PlanarDynamics.bounded_homeomorph_image_iff f).2 hb)
  rw [op.interior_eq] at gi
  rw [← f.image_frontier] at gf
  refine ⟨f.trans g,?_,?_⟩ <;> apply Set.ext <;> intro x
  · change x∈U ↔ g (f x)∈ball 0 1
    rw [← gi]
    simp
  · change x∈frontier U ↔ g (f x)∈sphere 0 1
    rw [← gf]
    simp

theorem circle_of_chart {O : Set Space} (e : Space ≃ₜ ℂ) (h : O=e ⁻¹' sphere 0 1) :
    Nonempty (Circle ≃ₜ O) := by
  have eq : e '' O = sphere 0 1 := by rw [h,e.image_preimage]
  exact ⟨((e.image O).trans (Homeomorph.setCongr eq)).symm⟩

/-- The center component is exactly the strict superlevel. Outside this
component every point off the level belongs to an unbounded component. -/
structure DiskLevel (Ω : Set Space) (H : Space → ℝ) (c : Space) (h : ℝ) : Prop where
  convex_above : Convex ℝ (above Ω H h)
  circle : Nonempty (Circle ≃ₜ level Ω H h)
  frontier_eq : frontier (above Ω H h) = level Ω H h
  compact : IsCompact (level Ω H h)
  interior_eq : connectedComponentIn (level Ω H h)ᶜ c = above Ω H h
  bounded_iff : ∀ p ∉ level Ω H h, IsBounded (connectedComponentIn (level Ω H h)ᶜ p) ↔ p∈above Ω H h

theorem disk_level {Ω : Set Space} {H W : Space → ℝ} {c : Space} {h : ℝ}
    (op : IsOpen Ω) (bounded : IsBounded Ω) (cont : Continuous H)
    (edge : ∀ z∈frontier Ω, H z=0) (hc : c∈Ω) (hh : h∈Ioo 0 (H c))
    (pos : ∀ z∈Ω, 0<W z) (conc : ConcaveOn ℝ Ω (fun z => W z*(H z-h))) :
    DiskLevel Ω H c h := by
  let U := above Ω H h
  have uc : c∈U := ⟨hc,hh.2⟩
  have uo : IsOpen U := op.inter (isOpen_lt continuous_const cont)
  have signs {z : Space} (hz : z∈Ω) : 0<W z*(H z-h) ↔ h<H z := by
    rw [mul_pos_iff_of_pos_left (pos z hz),sub_pos]
  have cv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have mem := conc.1 hx.1 hy.1 ha hb hab
    refine ⟨mem,(signs mem).mp ?_⟩
    exact (convex_Ioi (0:ℝ) ((signs hx.1).2 hx.2) ((signs hy.1).2 hy.2) ha hb hab).trans_le
      (conc.2 hx.1 hy.1 ha hb hab)
  have sub : U ⊆ Ω := fun _ hz => hz.1
  have cl : closure U ⊆ {z∈Ω | h≤H z} := by
    intro z hz
    have le := closure_minimal (s := U) (t := {z | h≤H z}) (fun _ hx => hx.2.le)
      (isClosed_le continuous_const cont) hz
    refine ⟨?_,le⟩
    by_contra no
    have hfr : z∈frontier Ω := ⟨closure_mono sub hz,by simpa [op.interior_eq] using no⟩
    exact (not_le_of_gt hh.1) ((edge z hfr) ▸ le)
  have fr : frontier U=level Ω H h := by
    ext z
    constructor
    · intro hz
      obtain ⟨mem,le⟩ := cl hz.1
      refine ⟨mem,le_antisymm ?_ le⟩
      exact le_of_not_gt (fun lt => hz.2 (uo.interior_eq.symm ▸ (show z∈U from ⟨mem,lt⟩)))
    · rintro ⟨hz,eq⟩
      have seg : openSegment ℝ z c ⊆ U := by
        rintro _ ⟨a,b,ha,hb,hab,rfl⟩
        have mem := conc.1 hz hc ha.le hb.le hab
        refine ⟨mem,(signs mem).1 ?_⟩
        have sg := conc.2 hz hc ha.le hb.le hab
        have wz : W z*(H z-h)=0 := by rw [eq,sub_self,mul_zero]
        exact lt_of_lt_of_le (by simpa only [wz,smul_eq_mul,mul_zero,zero_add] using
          (mul_pos hb ((signs hc).2 hh.2))) sg
      exact ⟨closure_mono seg (segment_subset_closure_openSegment (left_mem_segment ..)),
        fun mem => ((interior_subset (s := U) mem).2).ne' eq⟩
  obtain ⟨e,eu,ef⟩ := disk_chart uo cv ⟨c,uc⟩ (bounded.subset sub)
  rw [fr] at ef
  have mc : c∈e ⁻¹' ball 0 1 := eu ▸ uc
  have norm : ‖e c‖<1 := mem_ball_zero_iff.mp mc
  refine ⟨cv,circle_of_chart e ef,fr,?_,?_,?_⟩
  · rw [ef]
    exact e.isCompact_preimage.2 (isCompact_sphere ..)
  · change connectedComponentIn (level Ω H h)ᶜ c = U
    rw [ef,eu]
    exact PlanarDynamics.component_preimage_sphere_compl_of_norm_lt e norm
  · intro p hp
    rw [ef] at hp ⊢
    change _ ↔ p∈U
    rw [eu]
    exact PlanarDynamics.bounded_component_preimage_sphere_compl_iff e zero_le_one hp

/-- A zero first derivative of a positively weighted energy difference at
its own level makes that point a strict global maximum on the convex lens. -/
theorem strict_max_of_stationary {Ω : Set Space} {H W : Space→ℝ} {c : Space}
    (hc : c∈Ω) (pos : ∀ z∈Ω, 0<W z)
    (conc : StrictConcaveOn ℝ Ω (fun z => W z*(H z-H c)))
    (zero : ∀ v, HasDerivAt (fun t => W (ray c v t)*(H (ray c v t)-H c)) 0 0) :
    ∀ z∈Ω, z≠c → H z<H c := by
  intro z hz ne
  let v := z-c
  let f := fun t => W (ray c v t)*(H (ray c v t)-H c)
  have sc := strictConcave_ray conc hc hz ne
  have slope := sc.slope_lt_of_hasDerivAt (by norm_num : (0:ℝ)∈Icc 0 1)
    (by norm_num : (1:ℝ)∈Icc 0 1) zero_lt_one (zero v)
  have neg : W z*(H z-H c)<0 := by simpa [slope_def_field,f,v,ray_zero,ray_end] using slope
  exact sub_neg.mp (neg_of_mul_neg_right neg (pos z hz).le)

/-- Ordered energies have strictly reverse-ordered bounded interiors. The
higher level itself supplies a point witnessing strict containment. -/
theorem DiskLevel.nested {Ω : Set Space} {H : Space→ℝ} {c : Space} {h j : ℝ}
    (lh : DiskLevel Ω H c h) (lj : DiskLevel Ω H c j) (lt : h<j) :
    connectedComponentIn (level Ω H j)ᶜ c ⊂ connectedComponentIn (level Ω H h)ᶜ c := by
  rw [lj.interior_eq,lh.interior_eq]
  refine ⟨fun _ hz => ⟨hz.1,lt.trans hz.2⟩,?_⟩
  obtain ⟨e⟩ := lj.circle
  let w := e (1:Circle)
  have hw := w.property
  intro sub
  have eq : H w=j := hw.2
  have inside : w.val∈above Ω H h := ⟨hw.1,lt.trans_eq eq.symm⟩
  exact (sub inside).2.ne eq.symm

/-- The upstream nest predicate holds for any injectively indexed family
of such levels, with the same center and the actual complementary components. -/
theorem oneNest {ι : Type*} {Ω : Set Space} {H : Space→ℝ} {c : Space} {h : ι→ℝ}
    (hc : c∈Ω) (he : ∀ i, h i<H c) (inj : Function.Injective h)
    (disks : ∀ i, DiskLevel Ω H c (h i)) : PlanarDynamics.OneNest c (fun i => level Ω H (h i)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j ne
    exact Set.disjoint_left.mpr (fun _ hx hy => inj.ne ne (hx.2.symm.trans hy.2))
  · intro i
    have mem : c∈above Ω H (h i) := ⟨hc,he i⟩
    have off : c∉level Ω H (h i) := fun hc' => (he i).ne' hc'.2
    refine ⟨(disks i).interior_eq.symm ▸ mem,((disks i).bounded_iff c off).2 mem,?_⟩
    intro p hp
    rw [(disks i).interior_eq]
    exact (disks i).bounded_iff p hp
  · intro i j ne
    rcases lt_or_gt_of_ne (inj.ne ne) with ij|ji
    · exact Or.inr ((disks i).nested (disks j) ij)
    · exact Or.inl ((disks j).nested (disks i) ji)

end Waterdrop.ConvexLevels
