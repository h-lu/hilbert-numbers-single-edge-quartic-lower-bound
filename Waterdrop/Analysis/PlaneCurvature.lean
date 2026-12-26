module

public import Waterdrop.Analysis.PlaneSegments
public import Analysis.Calculus.MvPolynomialEvalPDeriv

@[expose] public section

/-! Strict concavity for polynomial perturbations of a convex graph gap.
On a compact spatial set a single small tilt makes the gap strongly concave
in both directions. The tilt also works for all small perturbations. -/

noncomputable section
namespace Waterdrop.PlaneCurvature
open Set Filter Polynomial
open scoped Topology Polynomial

abbrev Poly := MvPolynomial (Fin 2) ℝ

def slopeAt (P : Poly) (i : Fin 2) (z : Space) : ℝ := MvPolynomial.eval z (MvPolynomial.pderiv i P)

def second (P : Poly) (i j : Fin 2) (z : Space) : ℝ := slopeAt (MvPolynomial.pderiv i P) j z

@[fun_prop] theorem continuous_second (P : Poly) (i j : Fin 2) : Continuous (second P i j) :=
  ((AnalyticOnNhd.eval_mvPolynomial _).contDiff (n := 1)).continuous

theorem read_derivative (P : Poly) (z v : Space) (t : ℝ) :
    HasDerivAt (fun u => MvPolynomial.eval (ray z v u) P)
      (slopeAt P 0 (ray z v t)*v 0 + slopeAt P 1 (ray z v t)*v 1) t := by
  convert ((Hilbert16.evalPDeriv P (ray z v t)).1.comp_hasDerivAt t (ray_derivative z v t)) using 1
  · rfl
  · simp [slopeAt,Fin.sum_univ_two]

/-- A tilt of the undeformed gap; `R` is an arbitrary fixed polynomial
perturbation of that gap, before tilting. -/
def gap (g : ℝ[X]) (R : Poly) (θ : ℝ) (z : Space) : ℝ :=
  z 1 - g.eval (z 0) + θ * MvPolynomial.eval z R

def tilted (g : ℝ[X]) (R : Poly) (k θ : ℝ) (z : Space) : ℝ :=
  (1-k*z 1)*gap g R θ z

private def remainder (k : ℝ) (R : Poly) : Poly :=
  (1-MvPolynomial.C k*MvPolynomial.X 1)*R

private def ax (g : ℝ[X]) (R : Poly) (k θ : ℝ) (z : Space) :=
  -(1-k*z 1)*g.derivative.derivative.eval (z 0) + θ*second (remainder k R) 0 0 z

private def cross (g : ℝ[X]) (R : Poly) (k θ : ℝ) (z : Space) :=
  k*g.derivative.eval (z 0) + θ*(second (remainder k R) 0 1 z + second (remainder k R) 1 0 z)/2

private def ay (R : Poly) (k θ : ℝ) (z : Space) :=
  -2*k + θ*second (remainder k R) 1 1 z

private theorem tilt_second (g : ℝ[X]) (R : Poly) (k θ : ℝ) (z v : Space) (t : ℝ) :
    deriv (deriv (fun t => tilted g R k θ (ray z v t))) t =
      ax g R k θ (ray z v t)*(v 0)^2 + 2*cross g R k θ (ray z v t)*v 0*v 1 +
      ay R k θ (ray z v t)*(v 1)^2 := by
  let q := ray z v
  let P := remainder k R
  have first (t : ℝ) := ((g.hasDerivAt (q t 0)).comp t (coord_derivative z v 0 t))
  have next (t : ℝ) := ((g.derivative.hasDerivAt (q t 0)).comp t (coord_derivative z v 0 t))
  have top (t : ℝ) := (hasDerivAt_const t (1:ℝ)).sub ((coord_derivative z v 1 t).const_mul k)
  have bot (t : ℝ) := (coord_derivative z v 1 t).sub (first t)
  have e : (fun u => tilted g R k θ (q u)) = fun u =>
      (1-k*q u 1)*(q u 1-g.eval (q u 0)) + θ*MvPolynomial.eval (q u) P := by
    funext u
    simp [tilted,gap,P,remainder]
    ring
  rw [e]
  have d1 (u : ℝ) := (((top u).mul (bot u)).add ((read_derivative P z v u).const_mul θ)).deriv
  rw [show deriv (fun u => (1-k*q u 1)*(q u 1-g.eval (q u 0)) + θ*MvPolynomial.eval (q u) P) =
    _ from funext d1]
  have d2 := ((((bot t).const_mul (0-k*v 1)).add
    ((top t).mul ((hasDerivAt_const t (v 1)).sub ((next t).mul_const (v 0))))).add
    ((((read_derivative (MvPolynomial.pderiv 0 P) z v t).mul_const (v 0)).add
      ((read_derivative (MvPolynomial.pderiv 1 P) z v t).mul_const (v 1))).const_mul θ)).deriv
  change deriv _ _ = _
  exact d2.trans (by dsimp [ax,ay,cross,second,q,P,slopeAt]; ring)

/-- Strict negativity of all nonzero directional second derivatives, including
at the boundary of the comparison set. -/
def NegativeCurvature (F : Space→ℝ) (z : Space) : Prop :=
  ∀ v : Space, v≠0 → deriv (deriv (fun t => F (ray z v t))) 0 < 0

/-- Uniform in every point of the compact convex set, with a single
positive tilt and a two-sided open neighborhood of the deformation zero. -/
theorem tilted_strictConcave {K : Set Space} (compact : IsCompact K) (conv : Convex ℝ K)
    (g : ℝ[X]) (R : Poly) (curv : ∀ z∈K, 0<g.derivative.derivative.eval (z 0)) :
    ∃ k>0, ∀ᶠ θ : ℝ in 𝓝 0, StrictConcaveOn ℝ K (tilted g R k θ) ∧
      ∀ z∈K, NegativeCurvature (tilted g R k θ) z := by
  have chooseK : ∀ᶠ k : ℝ in 𝓝 0, ∀ z∈K, 0<1-k*z 1 ∧
      0<2*(1-k*z 1)*g.derivative.derivative.eval (z 0)-k*(g.derivative.eval (z 0))^2 := by
    apply compact.eventually_forall_of_forall_eventually
    intro z hz
    have c1 : Continuous (fun p : ℝ × Space => 1-p.1*p.2 1) := by fun_prop
    have c2 : Continuous (fun p : ℝ × Space =>
        2*(1-p.1*p.2 1)*g.derivative.derivative.eval (p.2 0)-p.1*(g.derivative.eval (p.2 0))^2) := by
      fun_prop
    have h1 : (0:ℝ)<1-(0:ℝ)*z 1 := by simp
    have h2 : (0:ℝ)<2*(1-(0:ℝ)*z 1)*g.derivative.derivative.eval (z 0)-0*(g.derivative.eval (z 0))^2 := by
      simpa using (mul_pos (by norm_num : (0:ℝ)<2) (curv z hz))
    exact (continuousAt_const.eventually_lt (c1.continuousAt (x := (0,z))) h1).and
      (continuousAt_const.eventually_lt (c2.continuousAt (x := (0,z))) h2)
  have pos : ∀ᶠ k : ℝ in 𝓝[>] 0, 0<k := self_mem_nhdsWithin
  obtain ⟨k,hk,h⟩ := (pos.and (chooseK.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨k,hk,?_⟩
  have matrix : ∀ᶠ θ : ℝ in 𝓝 0, ∀ z∈K, ax g R k θ z<0 ∧
      0<ax g R k θ z*ay R k θ z-(cross g R k θ z)^2 := by
    apply compact.eventually_forall_of_forall_eventually
    intro z hz
    have ca : Continuous (fun p : ℝ × Space => ax g R k p.1 p.2) := by
      unfold ax; fun_prop
    have cb : Continuous (fun p : ℝ × Space => cross g R k p.1 p.2) := by
      unfold cross; fun_prop
    have cc : Continuous (fun p : ℝ × Space => ay R k p.1 p.2) := by
      unfold ay; fun_prop
    have cdet := (ca.mul cc).sub (cb.pow 2)
    have hdet := mul_pos hk (h z hz).2
    refine (ca.continuousAt.eventually_lt continuousAt_const ?_).and
      (continuousAt_const.eventually_lt cdet.continuousAt ?_)
    · simpa [ax] using mul_neg_of_neg_of_pos (neg_neg_of_pos (h z hz).1) (curv z hz)
    · simp only [ax,ay,cross,zero_mul,zero_div,add_zero]
      linarith only [show -(1-k*z 1)*g.derivative.derivative.eval (z 0)*(-2*k)-
        (k*g.derivative.eval (z 0))^2 = k*(2*(1-k*z 1)*g.derivative.derivative.eval (z 0)-
        k*(g.derivative.eval (z 0))^2) by ring,hdet]
  filter_upwards [matrix] with θ mat
  refine ⟨?_,?_⟩
  swap
  · intro z hz v hv
    rw [tilt_second,ray_zero]
    apply quadratic_neg (mat z hz).1 (mat z hz).2
    by_contra! eq
    apply hv
    funext i
    fin_cases i
    · exact eq.1
    · exact eq.2
  apply strictConcave_of_rays conv
  intro z hz w hw ne
  have dir : (w-z) 0≠0 ∨ (w-z) 1≠0 := by
    by_contra! hn
    apply ne
    funext i
    fin_cases i
    · exact (sub_eq_zero.mp hn.1).symm
    · exact (sub_eq_zero.mp hn.2).symm
  apply strictConcaveOn_of_deriv2_neg' (convex_Icc ..)
  · have c : Continuous (fun t => ray z (w-z) t) := by unfold ray; fun_prop
    have cp := ((AnalyticOnNhd.eval_mvPolynomial R).contDiff (n := 1)).continuous.comp c
    unfold tilted gap
    fun_prop
  · intro t ht
    change deriv (deriv _) t < 0
    rw [tilt_second]
    exact quadratic_neg (mat _ (ray_mem conv hz hw ht)).1 (mat _ (ray_mem conv hz hw ht)).2 dir

/-- On the lower half-plane this positive weight converts the superlevel
inequality into one for a strictly concave function. -/
def weight (k : ℝ) (z : Space) : ℝ := (-z 1)⁻¹+k

theorem weight_pos {k : ℝ} {z : Space} (hk : 0<k) (hz : z 1<0) : 0<weight k z :=
  add_pos (inv_pos.mpr (neg_pos.mpr hz)) hk

theorem weighted_level {Ω : Set Space} {g : ℝ[X]} {R : Poly} {k θ : ℝ}
    (tilt : StrictConcaveOn ℝ Ω (tilted g R k θ)) (below : ∀ z∈Ω, z 1<0)
    {H : Space→ℝ} (energy : ∀ z∈Ω, H z = -z 1*gap g R θ z) {h : ℝ} (hh : 0≤h) :
    StrictConcaveOn ℝ Ω (fun z => weight k z*(H z-h)) := by
  have inv : ConvexOn ℝ Ω (fun z => (-z 1)⁻¹) := by
    refine ⟨tilt.1,?_⟩
    intro x hx y hy a b ha hb hab
    have q := (convexOn_zpow (𝕜 := ℝ) (-1)).2 (x := -(x 1)) (y := -(y 1))
      (neg_pos.mpr (below x hx)) (neg_pos.mpr (below y hy)) ha hb hab
    have mix : -((a • x+b • y) 1)=a • (-(x 1))+b • (-(y 1)) := by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    change (-((a • x+b • y) 1))⁻¹ ≤ _
    rw [mix]
    simpa only [zpow_neg_one] using q
  have cw : ConvexOn ℝ Ω (weight k) := inv.add (convexOn_const k tilt.1)
  have diff := tilt.sub_convexOn (cw.smul hh)
  apply diff.congr
  intro z hz
  change (1-k*z 1)*gap g R θ z - h*weight k z = weight k z*(H z-h)
  rw [energy z hz]
  unfold weight
  field_simp [(below z hz).ne]
  ring

end Waterdrop.PlaneCurvature
