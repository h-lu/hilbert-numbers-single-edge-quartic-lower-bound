module

public import Waterdrop.Lens.BottomGeometry

/-! Differentiation of the actual bottom equation and Hamiltonian. These
identities determine the two-component trace and the direction of travel. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens
open Polynomial Set Filter ChordExtension
open scoped Polynomial Topology ContDiff

def ordinateSlope (d : ℕ) (θ u : ℝ) : ℝ := 1+θ*d*u^(d-1)
def spatialSlope (m d : ℕ) (α : ℚ) (θ z : ℝ) : ℝ := m*z^(m-1)+θ*(slope α (m*d):ℝ)

theorem ordinateSlope_pos (d : ℕ) {θ u : ℝ} (ht : 0 ≤ θ) (hu : 0 ≤ u) : 0 < ordinateSlope d θ u :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg ht (Nat.cast_nonneg _)) (pow_nonneg hu _))

private theorem secant_deriv (α : ℚ) (k : ℕ) (z : ℝ) : HasDerivAt (realSecant α k) (slope α k:ℝ) z := by
  unfold realSecant
  simpa using (((hasDerivAt_id z).sub_const (1-(α:ℝ))).const_mul (slope α k:ℝ)).const_add ((1-(α:ℝ))^k)

theorem ordinate_tangent (m d : ℕ) (α : ℚ) {θ z : ℝ}
    (sm : ContDiffAt ℝ ω (Function.uncurry (ordinate m d α)) (θ,z))
    (root : ∀ᶠ q : ℝ × ℝ in 𝓝 (θ,z), ordinate m d α q.1 q.2+q.1*(ordinate m d α q.1 q.2)^d =
      q.2^m+q.1*realSecant α (m*d) q.2) :
    ordinateSlope d θ (ordinate m d α θ z)*deriv (ordinate m d α θ) z = spatialSlope m d α θ z := by
  let v := ordinate m d α θ
  have dv : DifferentiableAt ℝ v z := (sm.comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have eqn : (fun u => v u+θ*(v u)^d) =ᶠ[𝓝 z] (fun u => u^m+θ*realSecant α (m*d) u) :=
    (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun u : ℝ => (θ,u)) z).tendsto.eventually root
  have der := (dv.hasDerivAt.fun_add ((dv.hasDerivAt.fun_pow d).const_mul θ)).unique
    (((hasDerivAt_pow m z).fun_add ((secant_deriv α (m*d) z).const_mul θ)).congr_of_eventuallyEq eqn)
  change ordinateSlope d θ (v z)*deriv v z = _
  dsimp only [ordinateSlope,spatialSlope]
  linear_combination der

/-- Pc' times the physical derivative of the affine ordinate divided by α
equals Gc'. This holds simultaneously on the closed interval. -/
theorem graph_tangent {m : ℕ} (hm : 2 ≤ m) (d : ℕ) {α : ℚ} (ha : 0 < α) (ha' : α < 1) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (-1:ℝ) 1,
      let z := (coordZ α).eval x
      let u := ordinate m d α θ z
      0 < ordinateSlope d θ u ∧
      ordinateSlope d θ u*((slope α m:ℝ)+(scaleY m α/α)*deriv (bottomGraph m d α θ) x) =
        spatialSlope m d α θ z := by
  filter_upwards [ordinate_regular ha ha' m d, (self_mem_nhdsWithin : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ)] with θ h tp
  intro x hx
  let z := (coordZ α).eval x
  let v := ordinate m d α θ
  obtain ⟨sm,hpos,eqn,_⟩ := h z (coord_mem ha hx)
  have dv : DifferentiableAt ℝ v z := (sm.comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have dz : HasDerivAt (coordZ α).eval (α:ℝ) x := by simpa [coordZ] using ((coordZ α).hasDerivAt x)
  have dl : HasDerivAt (linePoly α m).eval ((slope α m:ℝ)*(α:ℝ)) x := by
    rw [show (linePoly α m).eval = realSecant α m ∘ (coordZ α).eval from funext (linePoly_value α m)]
    exact (secant_deriv α m z).comp x dz
  have dg : deriv (bottomGraph m d α θ) x = (deriv v z*(α:ℝ)-(slope α m:ℝ)*α)/scaleY m α :=
    (((dv.hasDerivAt.comp x dz).sub dl).div_const _).deriv
  have ar : (α:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  refine ⟨ordinateSlope_pos d tp.le hpos.le,?_⟩
  rw [dg]
  have cancel : (slope α m:ℝ)+(scaleY m α/α)*((deriv v z*α-(slope α m:ℝ)*α)/scaleY m α) = deriv v z := by
    field_simp [ar,(scaleY_pos hm ha).ne']
    ring
  rw [cancel]
  exact ordinate_tangent m d α sm eqn

/-- The physical vertical derivative of H is strictly positive on the open
bottom, fixing its Hamiltonian direction (x increasing). -/
theorem bottom_orientation (p : Parameters) (hb : 0 < scaleY p.m p.α) {x y : ℝ}
    (onCurve : point x y p.Δ = 0) (low : y < 0) (pos : 0 < point x y p.Y) (ht : 0 ≤ p.θ) :
    deriv (fun v => point x v p.H) y = -y*ordinateSlope p.d p.θ (point x y p.Y) ∧
      0 < deriv (fun v => point x v p.H) y := by
  have dy : HasDerivAt (fun v => point x v p.Y) (scaleY p.m p.α) y := by
    simp_rw [(eval_coordinates p x _).1]
    simpa using ((hasDerivAt_id y).const_mul (scaleY p.m p.α)).const_add ((linePoly p.α p.m).eval x)
  have dg : HasDerivAt (fun v => point x v p.Δ) (ordinateSlope p.d p.θ (point x y p.Y)) y := by
    simp_rw [(eval_coordinates p x _).2.1]
    apply (((dy.fun_add ((dy.fun_pow p.d).const_mul (p.θ:ℝ))).sub_const _).div_const _).congr_deriv
    dsimp [ordinateSlope]
    field_simp [hb.ne']
  have dh := (hasDerivAt_id y).neg.fun_mul dg
  have read : (fun v => point x v p.H) = fun v => -v*point x v p.Δ := funext fun v => (eval_coordinates p x v).2.2
  have D : deriv (fun v => -v*point x v p.Δ) y = (-1)*point x y p.Δ + (-y)*ordinateSlope p.d p.θ (point x y p.Y) := dh.deriv
  rw [read,D,onCurve]
  have θr : 0 ≤ (p.θ:ℝ) := by exact_mod_cast ht
  simpa using mul_pos (neg_pos.mpr low) (ordinateSlope_pos p.d θr pos.le)

end Waterdrop.Lens
