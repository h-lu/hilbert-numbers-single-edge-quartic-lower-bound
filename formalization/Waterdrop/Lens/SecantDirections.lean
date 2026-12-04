module

public import Waterdrop.Analysis.ExteriorDirections
public import Waterdrop.Lens.RegionalSpeed

/-! Homogenized Cartesian derivatives of the plane-class secant energy.
The finite-slope cones are transverse to the odd power correction. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens
open ExteriorDirections Set

structure SecantModel where
  n : ℕ
  α : ℝ
  β : ℝ
  θ : ℝ
  v : ℝ
  l : ℝ
  u : ℝ
  j : ℝ

namespace SecantModel
variable (p : SecantModel)

def Z (s x : ℝ) := s+p.α*x
def L (s x : ℝ) := p.v*s+p.l*p.Z s x
def Y (s x y : ℝ) := p.L s x+p.β*y
def J (s x : ℝ) := p.u*s+p.j*p.Z s x

/-- The components are β H_y and β H_x in physical coordinates at s=1. -/
def gradient (s : ℝ) (w : Pair) : Pair :=
  let x := w.1
  let y := w.2
  let z := p.Z s x
  let Y := p.Y s x y
  let dp := s^(p.n+1)+p.θ*(p.n+1)*Y^p.n*s
  let P := Y*s^(p.n+1)+p.θ*Y^(p.n+1)*s
  let G := z^(p.n+2)+p.θ*p.J s x*s^(p.n+1)
  (G-P-p.β*y*dp,p.α*y*((p.n+2)*z^(p.n+1)+p.θ*p.j*s^(p.n+1)-p.l*dp))

theorem continuous_gradient : Continuous (Function.uncurry p.gradient) := by
  change Continuous (fun v : ℝ×Pair => p.gradient v.1 v.2)
  simp only [gradient,Y,L,J,Z]
  fun_prop

theorem gradient_scale (k s x y : ℝ) :
    p.gradient (k*s) (k*x,k*y)=
      (k^(p.n+2)*(p.gradient s (x,y)).1,k^(p.n+2)*(p.gradient s (x,y)).2) := by
  have z : p.Z (k*s) (k*x)=k*p.Z s x := by dsimp [Z]; ring
  have l : p.L (k*s) (k*x)=k*p.L s x := by dsimp [L]; rw [z]; ring
  have v : p.Y (k*s) (k*x) (k*y)=k*p.Y s x y := by dsimp [Y]; rw [l]; ring
  have j : p.J (k*s) (k*x)=k*p.J s x := by dsimp [J]; rw [z]; ring
  simp only [gradient,z,v,j,mul_pow,pow_succ]
  congr 1 <;> ring

theorem gradient_top (x y : ℝ) :
    p.gradient 0 (x,y)=((p.α*x)^(p.n+2),p.α*y*(p.n+2)*(p.α*x)^(p.n+1)) := by
  simp [gradient,Z]
  ring

theorem transverse_top {a : ℕ} (odd : Odd a) (ap : 0<p.α) {x : ℝ} (hx : x≠0) (y : ℝ) :
    (p.gradient 0 (x,y)).1*x^a+(p.gradient 0 (x,y)).2*y^a≠0 := by
  rw [gradient_top]
  have identity : (p.α*x)^(p.n+2)*x^a+(p.α*y*(p.n+2)*(p.α*x)^(p.n+1))*y^a=
      p.α*(p.α*x)^(p.n+1)*(x^(a+1)+(p.n+2)*y^(a+1)) := by rw [pow_succ (p.α*x) (p.n+1),pow_succ x,pow_succ y]; ring
  change _≠0
  rw [identity]
  have even : Even (a+1) := odd.add_odd (by decide : Odd 1)
  have xp := lt_of_le_of_ne (even.pow_nonneg x) (pow_ne_zero _ hx).symm
  exact mul_ne_zero (mul_ne_zero ap.ne' (pow_ne_zero _ (mul_ne_zero ap.ne' hx)))
    (add_pos_of_pos_of_nonneg xp (mul_nonneg (by positivity) (even.pow_nonneg y))).ne'

end SecantModel
end Waterdrop.Lens
