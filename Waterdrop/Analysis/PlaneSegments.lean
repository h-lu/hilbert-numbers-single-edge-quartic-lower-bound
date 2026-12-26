module

public import Mathlib

/-! Segment tests for strict concavity and negative planar quadratic forms. -/

@[expose] public noncomputable section
namespace Waterdrop.PlaneCurvature
open Set
abbrev Space := Fin 2 → ℝ

def ray (z v : Space) (t : ℝ) : Space := z + t • v

theorem ray_zero (z v : Space) : ray z v 0 = z := by simp [ray]

theorem ray_end (z w : Space) : ray z (w-z) 1 = w := by simp [ray]

theorem ray_mix (z w : Space) (t : ℝ) : ray z (w-z) t = (1-t) • z + t • w := by
  funext i
  simp [ray]
  ring

theorem ray_mem {K : Set Space} (conv : Convex ℝ K) {z w : Space} (hz : z∈K) (hw : w∈K)
    {t : ℝ} (ht : t∈Icc 0 1) : ray z (w-z) t∈K := by
  rw [ray_mix]
  exact conv hz hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)

theorem ray_derivative (z v : Space) (t : ℝ) : HasDerivAt (ray z v) v t := by
  change HasDerivAt (fun u : ℝ => z + u • v) v t
  simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const v).const_add z)

theorem coord_derivative (z v : Space) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun u => ray z v u i) (v i) t := by
  simpa [ray] using (((hasDerivAt_id t).mul_const (v i)).const_add (z i))

/-- Negative definiteness of a real symmetric binary quadratic form. -/
theorem quadratic_neg {A B C u v : ℝ} (hA : A<0) (hdet : 0<A*C-B^2)
    (hne : u≠0 ∨ v≠0) : A*u^2+2*B*u*v+C*v^2<0 := by
  by_cases hv : v=0
  · subst v
    simpa using mul_neg_of_neg_of_pos hA (sq_pos_of_ne_zero (hne.resolve_right (not_not.mpr rfl)))
  · have pos := add_pos_of_nonneg_of_pos (sq_nonneg (A*u+B*v))
      (mul_pos hdet (sq_pos_of_ne_zero hv))
    have iden : A*(A*u^2+2*B*u*v+C*v^2)=(A*u+B*v)^2+(A*C-B^2)*v^2 := by ring
    exact (mul_pos_iff.mp (iden ▸ pos)).resolve_left (fun h => (not_lt_of_ge hA.le) h.1) |>.2

theorem strictConcave_of_rays {K : Set Space} {f : Space→ℝ} (conv : Convex ℝ K)
    (hr : ∀ z∈K, ∀ w∈K, z≠w →
      StrictConcaveOn ℝ (Icc (0:ℝ) 1) (fun t => f (ray z (w-z) t))) :
    StrictConcaveOn ℝ K f := by
  refine ⟨conv,?_⟩
  intro z hz w hw ne a b ha hb hab
  have h := (hr z hz w hw ne).2 (by norm_num : (0:ℝ)∈Icc 0 1) (by norm_num : (1:ℝ)∈Icc 0 1)
    (by norm_num) ha hb hab
  simpa [ray_zero,ray_end,ray_mix z w b,show 1-b=a by linarith] using h


theorem strictConcave_ray {Ω : Set Space} {F : Space→ℝ} (conc : StrictConcaveOn ℝ Ω F)
    {c z : Space} (hc : c∈Ω) (hz : z∈Ω) (ne : z≠c) :
    StrictConcaveOn ℝ (Icc (0:ℝ) 1) (fun t => F (ray c (z-c) t)) := by
  let v := z-c
  change StrictConcaveOn ℝ (Icc (0:ℝ) 1) (fun t => F (ray c v t))
  let a : ℝ →ᵃ[ℝ] Space := AffineMap.lineMap c z
  have path : ∀ t, a t=ray c v t := fun t => by simp [a,v,AffineMap.lineMap_apply,ray,add_comm]
  have inj : Function.Injective a := AffineMap.lineMap_injective ℝ ne.symm
  refine ⟨convex_Icc ..,?_⟩
  intro x hx y hy n a' b' ha hb hab
  have mx := ray_mem conc.1 hc hz hx
  have my := ray_mem conc.1 hc hz hy
  rw [← path] at mx my
  have q := conc.2 mx my (inj.ne n) ha hb hab
  have mix : a (a' • x+b' • y)=a' • a x+b' • a y := by
    simp only [path]
    funext i
    simp only [ray,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -(c i)*hab
  simpa only [← path,mix] using q

end Waterdrop.PlaneCurvature
