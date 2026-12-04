module

public import Waterdrop.Lens.PhysicalBoundary
public import Waterdrop.Lens.SpeedTrace
public import Waterdrop.Analysis.EdgeStability

/-! C¹ stability of the actual curved edge integral, including its ordinary
input derivative. This pays the bottom-error hypothesis of the common
rational chord extension. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.ChordExtension
open Polynomial Set RealAxis Pencil PlanarDynamics BottomTrace SpeedBarrier
open scoped Polynomial ContDiff

private theorem smooth_graph_point (P : Plane) {x : ℝ} {g : ℝ→ℝ}
    (hg : ContDiffAt ℝ 1 g x) (t : ℝ) :
    ContDiffAt ℝ 1 (fun q : ℝ×ℝ => point q.1 (g q.1) P) (x,t) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [point] using (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ×ℝ => (a:ℝ)) (x,t))
  | add P Q a b => simpa only [map_add,Pi.add_def] using a.add b
  | mul_X P i h =>
    have cases : i=0 ∨ i=1 := by omega
    rcases cases with rfl|rfl
    · simpa only [map_mul,PlaneBounds.point_X₀,Pi.mul_def] using h.mul (contDiffAt_fst (p := (x,t)))
    · simpa only [map_mul,PlaneBounds.point_X₁,Pi.mul_def,Function.comp_def] using h.mul (hg.comp (x,t) contDiffAt_fst)

theorem smooth_graph_input (A : Family) {x : ℝ} {g : ℝ→ℝ} (hg : ContDiffAt ℝ 1 g x) (t : ℝ) :
    ContDiffAt ℝ 1 (fun q : ℝ×ℝ => atInput q.1 (g q.1) q.2 A) (x,t) := by
  induction A using Polynomial.induction_on' with
  | add P Q a b => simpa only [map_add,Pi.add_def] using a.add b
  | monomial k a =>
    have h := (smooth_graph_point a hg t).mul (contDiffAt_snd.pow k)
    simpa [atInput,Pi.mul_def,Pi.pow_def] using h

/-- Positivity of Δ on the entire closed lens, including at the vertices. -/
theorem closed_gap {m d : ℕ} (hm : 2 ≤ m) {α θ : ℚ} (ha : 0<α) (ht : 0<θ)
    (x y y₀ : ℝ) (below : y₀≤y) :
    let p := Parameters.mk m d α θ
    0≤point x y₀ p.Y → point x y₀ p.Δ=0 → 0≤point x y p.Δ := by
  intro p start zero
  have sp := scaleY_pos hm ha
  have sy : point x y₀ p.Y≤point x y p.Y := by
    rw [(eval_coordinates p x y₀).1,(eval_coordinates p x y).1]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left below sp.le)
  rw [(eval_coordinates p x y₀).2.1] at zero
  rw [(eval_coordinates p x y).2.1]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ start sy p.d) (by exact_mod_cast ht.le : 0≤(θ:ℝ))
  exact div_nonneg (by have hz := (div_eq_zero_iff.mp zero).resolve_right sp.ne'; linarith) sp.le

theorem bracket_abs {ι : Type*} {J : ℝ→ℝ} {v : ι→ℝ} (B : SignedBrackets J 0 (1/2) v)
    (t : ℝ) (ht : t∈bracketInputs B) : |t|≤1 := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  have a := B.endpoints i
  exact abs_le.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩

/-- One tolerance suffices for the numerator trace and the speed trace. -/
theorem bottom_quotient_tolerance {ι : Type*} [Finite ι] {J : ℝ→ℝ} {v : ι→ℝ}
    (B : SignedBrackets J 0 (1/2) v) (Vb Sb : ℚ[X][X]) (spos : positiveOnEdge Sb (bracketInputs B)) :
    ∃ δ > (0:ℝ), ∀ (p : Parameters) (a b S : Family),
      (∀ x ∈ Icc (-1:ℝ) 1, ContDiffAt ℝ ω (bottomGraph p.m p.d p.α p.θ) x) →
      (∀ x ∈ Icc (-1:ℝ) 1, ∀ t : ℝ, 0<atInput x (bottomGraph p.m p.d p.α p.θ x) t S) →
      (∀ x ∈ Icc (-1:ℝ) 1, ∀ t : ℝ, |t|≤1 → let f := fun u => readFamily p a b x u-evalRat Vb x u
        max |f t| |deriv f t|<δ) →
      (∀ x ∈ Icc (-1:ℝ) 1, ∀ t : ℝ, |t|≤1 →
        let f := fun u => atInput x (bottomGraph p.m p.d p.α p.θ x) u S-evalRat Sb x u
        max |f t| |deriv f t|<δ) →
      let f := fun t => graphIntegral (bottomGraph p.m p.d p.α p.θ) a b S t-edgeIntegral Vb Sb t
      ∃ e < B.margin/8, ∀ t ∈ bracketInputs B, DifferentiableAt ℝ f t ∧ max |f t| |deriv f t|≤e := by
  let e := B.margin/32
  have ep : 0<e := div_pos B.positive (by norm_num)
  obtain ⟨δ,dp,stable⟩ := EdgeStability.ratio_integral_tolerance Vb Sb (bracketInputs_compact B) spos ep
  refine ⟨δ,dp,?_⟩
  intro p a b S smooth pos num speed f
  let g := bottomGraph p.m p.d p.α p.θ
  let A := fun q : ℝ×ℝ => readFamily p a b q.1 q.2
  let Q := fun q : ℝ×ℝ => atInput q.1 (g q.1) q.2 S
  have reg (x t : ℝ) (hx : x∈Icc (-1:ℝ) 1) : ContDiffAt ℝ 1 A (x,t) ∧ ContDiffAt ℝ 1 Q (x,t) := by
    have cg : ContDiffAt ℝ 1 g x := (smooth x hx).of_le le_top
    have cd : ContDiffAt ℝ 1 (deriv g) x := (smooth x hx).derivWithin le_top
    exact ⟨(smooth_graph_input a cg t).add ((smooth_graph_input b cg t).mul (cd.comp (x,t) contDiffAt_fst)),
      smooth_graph_input S cg t⟩
  have compare (A : ℝ×ℝ→ℝ) (V : ℚ[X][X]) {x t : ℝ} (c : ContDiffAt ℝ 1 A (x,t))
      (err : let f := fun u => A (x,u)-evalRat V x u; max |f t| |deriv f t|<δ) :
      dist (EdgeStability.jet A (x,t)) (EdgeStability.jet (fun q => evalRat V q.1 q.2) (x,t))<δ := by
    have a : DifferentiableAt ℝ (fun u => A (x,u)) t :=
      (c.comp t (f := fun u => (x,u)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have b : DifferentiableAt ℝ (fun u => evalRat V x u) t :=
      ((evalRat_contDiff V 1).contDiffAt.comp t (f := fun u => (x,u)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    dsimp only at err
    rwa [deriv_fun_sub a b] at err
  refine ⟨2*e,by dsimp [e]; linarith [B.positive],stable A Q (fun x hx t _ =>
    ⟨(reg x t hx).1,(reg x t hx).2,pos x hx t⟩) ?_⟩
  exact fun x hx t ht => ⟨compare A Vb (reg x t hx).1 (num x hx t (bracket_abs B t ht)),
    compare Q Sb (reg x t hx).2 (speed x hx t (bracket_abs B t ht))⟩

end Waterdrop.Lens.ChordExtension
