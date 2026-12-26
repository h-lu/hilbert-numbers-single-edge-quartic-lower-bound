module

public import Waterdrop.Analysis.RadialNest
public import Waterdrop.Dynamics.ReturnCycles

@[expose] public section

/-! The closed perturbed flight crosses its initial ray only at the first
return. Its positive angular velocity therefore gives a positive radial
graph. The disjoint energy bands order the bounded complementary components. -/

noncomputable section
namespace Waterdrop.Lens
open Set Function Hilbert16Target PlaneCurvature PolarBoundary PlanarDynamics
open scoped Topology ContDiff

private def complexCoordinates : Space ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm

private def centerChart (c : Space) : Space ≃ₜ ℂ :=
  (Homeomorph.addRight (-c)).trans complexCoordinates.toHomeomorph

private theorem centerChart_apply (c z : Space) : centerChart c z=complexCoordinates (z-c) := by
  rfl

private theorem chart_center (c : Space) : centerChart c c=0 := by
  rw [centerChart_apply,sub_self,map_zero]

namespace SectionReturns
variable {p : Parameters} {c : Space} {g : EnergyGeometry p c} {A : Waterdrop.Family}
variable {W : EnergyWindow (atPoint p.H c)} (R : SectionReturns g A W)

private theorem radial_flight {ε s : ℝ} (he : ε∈Ioo (-R.δ) R.δ) (hs : s∈R.labels)
    (fixed : R.signedMap ε s=s)
    (band : ∀ z∈R.turnImage ε s, z∈lensSet (bottomGraph p.m p.d p.α p.θ) ∧
      atPoint p.H z-W.middle∈W.labels ∧ 0<area (z-c) (fieldValue (A.field ε) z)) :
    ∃ ρ : C(Circle,ℝ), (∀ u, 0<ρ u) ∧ centerChart c '' R.turnImage ε s=radialGraph ρ := by
  let path := fun t => R.flow ((ε,s),t)
  let γ := fun t => centerChart c (path t)
  let T := R.time (ε,s)
  let S := g.signedSection W
  have ret := R.signed ε he
  have hit := ret.first s hs
  have start : path 0∈sectionRay c := ((g.section_image W _).1 hit.starts).2.1
  have props (t) (ht : t∈Icc 0 T) := band (path t) (mem_image_of_mem _ ht)
  have nz (t) (ht : t∈Icc 0 T) : γ t≠0 := by
    intro hz
    have eq : path t=c := (centerChart c).injective (hz.trans (chart_center c).symm)
    have orient := (props t ht).2.2
    simp [eq,area] at orient
  have close : γ T=γ 0 := by
    change S.coordinate (path T)=s at fixed
    obtain ⟨v,hv,eq⟩ := hit.returns
    change S.parametrization v=path T at eq
    rw [← eq,S.left_inverse v hv] at fixed
    exact congrArg (centerChart c) ((eq.symm.trans (congrArg S.parametrization fixed)).trans (ret.starts s hs).symm)
  have C (t) (ht : t∈Icc 0 T) : ContDiffAt ℝ 1 γ t := by
    have flight := (R.flight (ε,s) ⟨he,hs⟩ t ht).1
    have smooth : ContDiffAt ℝ 1 path t := flight.comp t (contDiffAt_const.prodMk contDiffAt_id)
    exact complexCoordinates.contDiff.contDiffAt.comp t (smooth.sub contDiffAt_const)
  have angular (t) (ht : t∈Ioo 0 T) : 0<angularDet (γ t) (deriv γ t) := by
    have motion := (R.flight (ε,s) ⟨he,hs⟩ t (Ioo_subset_Icc_self ht)).2
    have d : HasDerivAt γ (complexCoordinates (fieldValue (A.field ε) (path t))) t :=
      complexCoordinates.hasFDerivAt.comp_hasDerivAt t (motion.sub_const c)
    rw [d.deriv]
    exact (props t (Ioo_subset_Icc_self ht)).2.2
  have first (t) (ht : t∈Ioo 0 T) : PlanarDynamics.direction (γ t)≠PlanarDynamics.direction (γ 0) := by
    intro same
    have firstRay := Waterdrop.positive_real_of_same_direction (nz t (Ioo_subset_Icc_self ht))
      (show (γ 0).im=0 from sub_eq_zero.mpr start.1) (show 0<(γ 0).re from sub_pos.mpr start.2) same
    have physical : path t∈sectionRay c := ⟨sub_eq_zero.mp firstRay.1, sub_pos.mp firstRay.2⟩
    obtain ⟨inside,labels,_⟩ := props t (Ioo_subset_Icc_self ht)
    exact hit.avoids t ht ((g.section_image W _).2 ⟨inside,physical,labels⟩)
  obtain ⟨ρ,pos,graph⟩ := radialGraph_of_positive_first_ray_return hit.positive C nz angular close first
  exact ⟨ρ,pos,by simpa only [turnImage,Set.image_image] using graph⟩

theorem CycleBranches.oneNest {ι : Type*} {e left right : ι→ℝ} {q : ι→ℝ→ℝ} {δ : ℚ}
    (branches : R.CycleBranches e left right q δ)
    (included : ∀ i h, h∈Ioo (left i) (right i) → h∈R.energies)
    (apart : ∀ i j, i≠j → Disjoint (Icc (left i) (right i)) (Icc (left j) (right j)))
    {ε : ℝ} (he : ε∈Ioo (0:ℝ) (δ:ℝ)) : OneNest c (fun i => R.turnImage ε (q i ε)) := by
  have interval : ε∈Ioo (-R.δ) R.δ := ⟨(neg_lt_zero.mpr R.positive).trans he.1,he.2.trans branches.threshold.2⟩
  have graphs (i) := R.radial_flight interval (branches.fixed ε he i).1 (branches.fixed ε he i).2 (by
    intro z hz
    obtain ⟨inside,level,angular⟩ := branches.bands ε he i z hz
    exact ⟨inside,(R.signed ε interval).input_range (included i _ level),angular⟩)
  choose ρ pos graph using graphs
  apply Waterdrop.charted_radial_oneNest (centerChart c) (chart_center c) pos graph
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z zi zj
  exact Set.disjoint_left.mp (apart i j hij) (Ioo_subset_Icc_self (branches.bands ε he i z zi).2.1)
    (Ioo_subset_Icc_self (branches.bands ε he j z zj).2.1)

end SectionReturns
end Waterdrop.Lens
