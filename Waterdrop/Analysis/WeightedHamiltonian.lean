module

public import Waterdrop.Analysis.PlaneCurvature

@[expose] public section

/-! A tilted gap with negative curvature gives a nondegenerate maximum
of its product with the negative ordinate at every positive stationary level. -/

noncomputable section
namespace Waterdrop.PlaneCurvature
open MvPolynomial

def directional (P : Poly) (z v : Space) : ℝ :=
  slopeAt P 0 z*v 0+slopeAt P 1 z*v 1

def quadratic (P : Poly) (z v : Space) : ℝ :=
  (second P 0 0 z*v 0+second P 0 1 z*v 1)*v 0+
    (second P 1 0 z*v 0+second P 1 1 z*v 1)*v 1

theorem directional_derivative (P : Poly) (z v : Space) (t : ℝ) :
    HasDerivAt (fun u => directional P (ray z v u) v) (quadratic P (ray z v t) v) t :=
  ((read_derivative (pderiv 0 P) z v t).mul_const (v 0)).add
    ((read_derivative (pderiv 1 P) z v t).mul_const (v 1))

theorem read_second (P : Poly) (z v : Space) :
    deriv (deriv (fun t => eval (ray z v t) P)) 0=quadratic P z v := by
  rw [show deriv (fun t => eval (ray z v t) P)=(fun t => directional P (ray z v t) v)
    from funext fun u => (read_derivative P z v u).deriv]
  simpa only [ray_zero] using (directional_derivative P z v 0).deriv

private theorem product_first (P : Poly) (a b : ℝ) (z v : Space) (t : ℝ) :
    HasDerivAt (fun u => (a+b*ray z v u 1)*eval (ray z v u) P)
      (b*v 1*eval (ray z v t) P+(a+b*ray z v t 1)*directional P (ray z v t) v) t := by
  exact (((coord_derivative z v 1 t).const_mul b).const_add a).mul (read_derivative P z v t)

theorem product_second (P : Poly) (a b : ℝ) (z v : Space) :
    deriv (deriv (fun u => (a+b*ray z v u 1)*eval (ray z v u) P)) 0 =
      2*b*v 1*directional P z v+(a+b*z 1)*quadratic P z v := by
  rw [show deriv (fun u => (a+b*ray z v u 1)*eval (ray z v u) P)=_ from
    funext fun u => (product_first P a b z v u).deriv]
  have d := (((read_derivative P z v 0).const_mul (b*v 1)).add
    ((((coord_derivative z v 1 0).const_mul b).const_add a).mul (directional_derivative P z v 0))).deriv
  exact d.trans (by simp only [ray_zero,directional]; ring)

/-- No closeness assumption on the stationary point enters the curvature
transfer. The two product identities hold along the same physical line. -/
theorem energy_negative_curvature {P : Poly} {H : Space→ℝ} {z : Space} {k : ℝ}
    (hk : 0<k) (hy : z 1<0) (gap : 0<eval z P) (he : ∀ w, H w= -w 1*eval w P)
    (crit : ∀ v, HasDerivAt (fun t => H (ray z v t)) 0 0)
    (tilt : NegativeCurvature (fun w => (1-k*w 1)*eval w P) z) : NegativeCurvature H z := by
  intro v hv
  have base : (fun u => H (ray z v u))=(fun u => (0+(-1)*ray z v u 1)*eval (ray z v u) P) := by
    funext u; simp [he]
  have d := crit v
  rw [base] at d ⊢
  have stationary := d.unique (product_first P 0 (-1) z v 0)
  simp only [ray_zero,zero_add,neg_mul] at stationary
  have bent := tilt v hv
  change deriv (deriv (fun u => (1-k*ray z v u 1)*eval (ray z v u) P)) 0<0 at bent
  simp only [sub_eq_add_neg,← neg_mul] at bent
  rw [product_second] at bent ⊢
  let D := directional P z v
  let Q := quadratic P z v
  have s : z 1*D= -(v 1*eval z P) := by dsimp [D]; linarith
  have dpos : 0≤v 1*D := by
    apply nonneg_of_mul_nonneg_right _ (neg_pos.mpr hy)
    have iden : -z 1*(v 1*D)=(v 1)^2*eval z P := by linear_combination -(v 1)*s
    rw [iden]
    exact mul_nonneg (sq_nonneg _) gap.le
  have factor : 0<1-k*z 1 := by nlinarith [mul_neg_of_pos_of_neg hk hy]
  have ent : (1-k*z 1)*(2*(-1)*v 1*D+(0+(-1)*z 1)*Q) =
      (-z 1)*(2*(-k)*v 1*D+(1+(-k)*z 1)*Q)-2*v 1*D := by ring
  have hn := mul_neg_of_pos_of_neg (neg_pos.mpr hy) bent
  apply neg_of_mul_neg_right (a := 1-k*z 1) _ factor.le
  rw [ent]
  change -z 1*(2*(-k)*v 1*D+(1+(-k)*z 1)*Q)<0 at hn
  linarith only [hn,dpos]

/-- Negative curvature of a polynomial implies the positive determinant
of its matrix of evaluated formal second partials. -/
theorem hessian_det_pos {P : Poly} {z : Space} (neg : NegativeCurvature (fun w => eval w P) z) :
    0 < (Matrix.det (fun i j : Fin 2 => second P i j z)) := by
  let A := second P 0 0 z
  let B := second P 0 1 z
  let C := second P 1 0 z
  let D := second P 1 1 z
  have q (u v : ℝ) (hv : u≠0 ∨ v≠0) : A*u^2+(B+C)*u*v+D*v^2<0 := by
    have ne : (![u,v] : Space)≠0 := by
      intro eq
      rcases hv with hu|hv
      · exact hu (congrFun eq 0)
      · exact hv (congrFun eq 1)
    have b := neg _ ne
    rw [read_second] at b
    dsimp [quadratic] at b
    dsimp [A,B,C,D]
    linarith only [b]
  have a : A<0 := by simpa using q 1 0 (.inl one_ne_zero)
  have test := q (-(B+C)) (2*A) (.inr (mul_ne_zero (by norm_num) a.ne))
  have ent : A*(-(B+C))^2+(B+C)*(-(B+C))*(2*A)+D*(2*A)^2 =
      A*(4*(A*D-B*C)-(B-C)^2) := by ring
  rw [ent] at test
  have positive := pos_of_mul_neg_right test a.le
  calc
    0 < A*D-B*C := by linarith [sq_nonneg (B-C)]
    _ = _ := (Matrix.det_fin_two (fun i j : Fin 2 => second P i j z)).symm

end Waterdrop.PlaneCurvature
