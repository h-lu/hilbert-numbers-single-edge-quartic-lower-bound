module

public import Waterdrop.Dynamics.GraphLens
public import Waterdrop.Lens.DeformedGap

@[expose] public section

/-! The two transverse chord intersections and the determinant of the
unperturbed speed-weighted Hamiltonian field at a lens vertex. -/

noncomputable section
namespace Waterdrop.Lens
open Set MvPolynomial Hilbert16Target PlaneCurvature ChordExtension

theorem chord_end_regular {m d : ℕ} {α θ : ℚ} (hm : 2 ≤ m) (ha : 0<α)
    {b k : ℝ} (sc : StrictConcaveOn ℝ (lensBox b) (tilted (baseGraph m α) (toReal (gapPerturbation m d α)) k θ))
    {z w : Space} (hz : z∈lensBox b) (hw : w∈lensBox b) (ne : w≠z) (zy : z 1=0) (wy : w 1=0)
    (zd : atPoint (Parameters.mk m d α θ).Δ z=0) (wd : atPoint (Parameters.mk m d α θ).Δ w=0) :
    atPoint (pderiv 0 (Parameters.mk m d α θ).Δ) z≠0 := by
  let p := Parameters.mk m d α θ
  let v := w-z
  have vy : v 1=0 := by simp [v,zy,wy]
  have y0 (t : ℝ) : ray z v t 1=0 := by simp [ray,zy,vy]
  have along : (fun t => tilted (baseGraph m α) (toReal (gapPerturbation m d α)) k θ (ray z v t)) =
      fun t => atPoint p.Δ (ray z v t) := by
    funext t
    rw [atPoint_eq_point,gap_coordinates hm d ha θ]
    simp [tilted,y0]
  have cv := strictConcave_ray sc hz hw ne
  change StrictConcaveOn ℝ (Icc (0:ℝ) 1)
    (fun t => tilted (baseGraph m α) (toReal (gapPerturbation m d α)) k θ (ray z v t)) at cv
  rw [along] at cv
  intro h
  have d := atPoint_ray p.Δ z v 0
  rw [ray_zero,h,vy,zero_mul,mul_zero,add_zero] at d
  have bad := cv.slope_lt_of_hasDerivAt (by norm_num : (0:ℝ)∈Icc 0 1)
    (by norm_num : (1:ℝ)∈Icc 0 1) zero_lt_one d
  simp [slope_def_field,v,ray_zero,ray_end,zd,wd,p] at bad

theorem vertex_saddle (p : Parameters) (A : Waterdrop.Family) (hA : A.H=p.H) (z : Space)
    (hy : z 1=0) (dz : atPoint p.Δ z=0) (dx : atPoint (pderiv 0 p.Δ) z≠0)
    (speed : atPoint A.S z≠0) : Saddle (A.field 0) z := by
  have zero : Critical A.H z := by
    rw [hA]
    simp [Critical,Parameters.H,atPoint,toReal,pderiv_X,hy] at dz ⊢
    exact dz
  refine ⟨(drift_zero_iff speed).2 zero,?_⟩
  let J : Matrix (Fin 2) (Fin 2) ℝ := fun i j => eval z (pderiv j (A.field 0 i))
  have det : J.det= -(atPoint A.S z*atPoint (pderiv 0 p.Δ) z)^2 := by
    rw [Matrix.det_fin_two J]
    simp only [atPoint,toReal,eval_map] at dz ⊢
    simp [J,Family.field,Family.drift,hA,Parameters.H,toReal,pderiv_map,pderiv_X,hy,dz]
    ring
  change J.det<0
  rw [det]
  exact neg_neg_of_pos (sq_pos_of_ne_zero (mul_ne_zero speed dx))

end Waterdrop.Lens
