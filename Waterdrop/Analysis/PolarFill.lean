module

public import Waterdrop.Analysis.PolarBoundary
public import Waterdrop.Analysis.RuledForm

/-! Filling a convex polar orbit sweeps its entire interior up to the
one omitted ray of a single angular chart. -/

@[expose] public noncomputable section
namespace Waterdrop.PolarBoundary
open Set MeasureTheory Filter PlaneCurvature RuledGreen
open scoped Topology ContDiff

abbrev coord : Space ≃L[ℝ] XY := ContinuousLinearEquiv.finTwoArrow ℝ ℝ

def radialVector (U : Set Space) (c : Space) (t : ℝ) := coord (path U c t-c)

theorem Domain.inside_radius {U : Set Space} {c : Space} (d : Domain U c) (t : ℝ) {r : ℝ} (hr : 0≤r) :
    place c t r∈U ↔ r<radius U c t := by
  have g := d.centered_domain
  change r • direction t ∈ centered U c ↔ _
  rw [← g.isOpen.interior_eq,← gauge_lt_one_iff_mem_interior g.convex (g.isOpen.mem_nhds g.center),
    gauge_smul_of_nonneg hr]
  change r*gauge (centered U c) (direction t)<1 ↔ r<(gauge (centered U c) (direction t))⁻¹
  rw [← lt_div_iff₀ (d.gauge_pos_direction t),one_div]

theorem fill_place (U : Set Space) (c : Space) (q : XY) :
    fill (fun _ => coord c) (radialVector U c) q=coord (place c q.2 (q.1*radius U c q.2)) := by
  ext <;> simp [fill,radialVector,path,place,mul_assoc]

theorem fill_polar (U : Set Space) (c : Space) (q : XY) :
    fill (fun _ => coord c) (radialVector U c) q =
      coord c+polarCoord.symm (q.1*radius U c q.2,q.2) := by
  rw [fill_place]
  rfl

theorem Domain.fill_injective {U : Set Space} {c : Space} (d : Domain U c) :
    InjOn (fill (fun _ => coord c) (radialVector U c))
      (Ioo (0:ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
  intro p hp q hq eq
  rw [fill_polar,fill_polar] at eq
  have r := polarCoord.symm.injOn (show (p.1*radius U c p.2,p.2)∈polarCoord.target from
    ⟨mul_pos hp.1.1 (d.radius_pos _),hp.2⟩) (show (q.1*radius U c q.2,q.2)∈polarCoord.target from
    ⟨mul_pos hq.1.1 (d.radius_pos _),hq.2⟩) (add_left_cancel eq)
  have t := congrArg Prod.snd r
  have s := congrArg Prod.fst r
  change p.2=q.2 at t
  change p.1*radius U c p.2=q.1*radius U c q.2 at s
  rw [t] at s
  exact Prod.ext (mul_right_cancel₀ (d.radius_pos _).ne' s) t

theorem Domain.fill_mem_closure {U : Set Space} {c : Space} (d : Domain U c) (q : XY) (hs : q.1∈Icc 0 1) :
    coord.symm (fill (fun _ => coord c) (radialVector U c) q)∈closure U := by
  rw [fill_place,ContinuousLinearEquiv.symm_apply_apply]
  rcases hs.2.eq_or_lt with h|h
  · rw [h,one_mul]
    exact frontier_subset_closure (((d.on_ray _ (d.radius_pos _).le).2 rfl))
  · exact subset_closure ((d.inside_radius _ (mul_nonneg hs.1 (d.radius_pos _).le)).2
      (mul_lt_of_lt_one_left (d.radius_pos _) h))

theorem Domain.fill_image_ae {U : Set Space} {c : Space} (d : Domain U c) :
    fill (fun _ => coord c) (radialVector U c) '' (Ioo (0:ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi)
      =ᵐ[volume] coord.symm ⁻¹' U := by
  have good : ∀ᵐ z : XY ∂volume, z-coord c∈polarCoord.source := by
    have source : ∀ᵐ z : XY ∂volume, z∈polarCoord.source :=
      polarCoord_source_ae_eq_univ.mono (fun z eq => eq.mpr (mem_univ z))
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume (-coord c)).quasiMeasurePreserving.ae source
  filter_upwards [good] with z hz
  constructor
  · rintro ⟨q,hq,rfl⟩
    change coord.symm (fill _ _ q)∈U
    rw [fill_place,ContinuousLinearEquiv.symm_apply_apply]
    exact (d.inside_radius _ (mul_pos hq.1.1 (d.radius_pos _)).le).2
      (mul_lt_of_lt_one_left (d.radius_pos _) hq.1.2)
  · intro h
    let p := polarCoord (z-coord c)
    have hp : p∈polarCoord.target := polarCoord.map_source hz
    have pos : 0<p.1 := hp.1
    have k := d.radius_pos p.2
    have polar : coord (place c p.2 p.1)=z := by
      change coord c+polarCoord.symm p=z
      rw [show polarCoord.symm p=z-coord c from polarCoord.left_inv hz]
      abel
    have mem : place c p.2 p.1∈U := by
      change coord.symm z∈U at h
      rwa [← polar,ContinuousLinearEquiv.symm_apply_apply] at h
    have lt := (d.inside_radius _ pos.le).1 mem
    refine ⟨(p.1/radius U c p.2,p.2),⟨⟨div_pos pos k,(div_lt_one k).2 lt⟩,hp.2⟩,?_⟩
    rw [fill_place]
    simpa only [div_mul_cancel₀ _ k.ne'] using polar

end Waterdrop.PolarBoundary
