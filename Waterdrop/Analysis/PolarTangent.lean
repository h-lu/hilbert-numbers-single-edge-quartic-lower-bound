module

public import Waterdrop.Analysis.PolarBoundary

/-! Oriented area and the physical time scale of a polar tangent. -/

@[expose] public noncomputable section
namespace Waterdrop.PolarBoundary
open PlaneCurvature

def area (u v : Space) : ℝ := u 0*v 1-u 1*v 0

def squareRadius (u : Space) : ℝ := (u 0)^2+(u 1)^2

def rotation (t : ℝ) : Space := ![-Real.sin t,Real.cos t]

theorem direction_derivative (t : ℝ) : HasDerivAt direction (rotation t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t

theorem place_derivative (c : Space) {r : ℝ→ℝ} {d t : ℝ} (hr : HasDerivAt r d t) :
    HasDerivAt (fun u => place c u (r u)) (d • direction t+r t • rotation t) t := by
  rw [add_comm (d • direction t)]
  exact (hr.smul (direction_derivative t)).const_add c

theorem place_square (c : Space) (t r : ℝ) : squareRadius (place c t r-c)=r^2 := by
  change (c 0+r*Real.cos t-c 0)^2+(c 1+r*Real.sin t-c 1)^2=r^2
  linear_combination r^2*(Real.sin_sq_add_cos_sq t)

theorem place_area (c : Space) (t r d : ℝ) :
    area (place c t r-c) (d • direction t+r • rotation t)=r^2 := by
  change (c 0+r*Real.cos t-c 0)*(d*Real.sin t+r*Real.cos t)-
    (c 1+r*Real.sin t-c 1)*(d*Real.cos t+r*(-Real.sin t))=r^2
  linear_combination r^2*(Real.sin_sq_add_cos_sq t)

/-- An energy tangent has the Hamiltonian direction. Its angular
normalization determines its speed in physical time. -/
theorem scaled_tangent {u v : Space} {hx hy S : ℝ} (nonzero : squareRadius u≠0)
    (normal : hx*v 0+hy*v 1=0) (oriented : area u v=squareRadius u) :
    (area u ![S*hy,-(S*hx)]/squareRadius u) • v= ![S*hy,-(S*hx)] := by
  funext i
  fin_cases i
  · change ((u 0*(-(S*hx))-u 1*(S*hy))/squareRadius u)*v 0=S*hy
    rw [div_mul_eq_mul_div,div_eq_iff nonzero,← oriented]
    unfold area
    linear_combination -(S*u 0)*normal
  · change ((u 0*(-(S*hx))-u 1*(S*hy))/squareRadius u)*v 1= -(S*hx)
    rw [div_mul_eq_mul_div,div_eq_iff nonzero,← oriented]
    unfold area
    linear_combination -(S*u 1)*normal

end Waterdrop.PolarBoundary
