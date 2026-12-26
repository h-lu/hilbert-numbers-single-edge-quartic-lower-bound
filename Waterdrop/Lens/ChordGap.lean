module

public import Waterdrop.Lens.ChordExtension
public import Mathlib.Analysis.Convex.Deriv

/-! Strict positivity of the actual physical gap on the open chord, uniformly
for all sufficiently small positive rational lens parameters. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens
open Polynomial Set Filter ChordExtension
open scoped Polynomial Topology

/-- Strict negative curvature on a compact interval persists under a small
polynomial perturbation. Fixed zero endpoints then give a positive interior. -/
theorem positive_secant_gap {l r : ℝ} (lr : l < r) (f g : ℝ[X])
    (ends : f.eval l = 0 ∧ f.eval r = 0 ∧ g.eval l = 0 ∧ g.eval r = 0)
    (curvature : ∀ x ∈ Icc l r, f.derivative.derivative.eval x < 0) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∀ x ∈ Ioo l r, 0 < (f+C θ*g).eval x := by
  have h : ∀ᶠ θ : ℝ in 𝓝 0, ∀ x ∈ Icc l r,
      f.derivative.derivative.eval x + θ*g.derivative.derivative.eval x < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have hc : Continuous (fun z : ℝ × ℝ => f.derivative.derivative.eval z.2+
        z.1*g.derivative.derivative.eval z.2) :=
      (f.derivative.derivative.continuous.comp continuous_snd).add
        (continuous_fst.mul (g.derivative.derivative.continuous.comp continuous_snd))
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using curvature x hx)
  filter_upwards [h] with θ ht
  let p := f+C θ*g
  have d (v : ℝ[X]) : deriv v.eval = v.derivative.eval := funext fun x => v.deriv
  have concave : StrictConcaveOn ℝ (Icc l r) p.eval := by
    apply strictConcaveOn_of_deriv2_neg' (convex_Icc ..) p.continuous.continuousOn
    intro x hx
    change deriv (deriv p.eval) x < 0
    rw [d,d]
    simpa [p,derivative_C_mul] using ht x hx
  intro x hx
  simpa [p,ends.1,ends.2.1,ends.2.2.1,ends.2.2.2] using concave.lt_on_openSegment
    (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr.ne (Ioo_subset_openSegment hx)

def coordZ (α : ℚ) : ℝ[X] := 1+C (α:ℝ)*X

def linePoly (α : ℚ) (k : ℕ) : ℝ[X] :=
  C (((1-α)^k:ℚ):ℝ) + C (slope α k:ℝ)*(coordZ α-C ((1-α:ℚ):ℝ))

theorem line_end {α : ℚ} (ha : α ≠ 0) (k : ℕ) {x : ℚ} (hx : x = -1 ∨ x = 1) :
    (linePoly α k).eval (x:ℝ) = ((coordZ α).eval (x:ℝ))^k := by
  have eqn : secant α k (1+α*x) = (1+α*x)^k := by
    rcases hx with rfl | rfl
    · simpa [sub_eq_add_neg] using (secant_ends ha k).1
    · simpa using (secant_ends ha k).2
  have cast := congrArg (fun q : ℚ => (q:ℝ)) eqn
  simpa [linePoly,coordZ,secant] using cast

private theorem gap_formula (m d : ℕ) (α θ : ℚ) (x : ℝ) :
    point x 0 (Parameters.mk m d α θ).Δ =
      (((Parameters.mk m d α θ).β:ℚ):ℝ)⁻¹ *
        ((linePoly α m-(coordZ α)^m).eval x + θ*((linePoly α m)^d-linePoly α (m*d)).eval x) := by
  simp [point,Parameters.Δ,Parameters.Y,Parameters.line,Parameters.z,linePoly,coordZ]
  ring_nf
  simp

/-- One positive real threshold works along the entire closed chord for the
rational family (D.1)–(D.2). The two endpoint values are exactly zero. -/
theorem chord_gap_threshold {m : ℕ} (hm : 2 ≤ m) (d : ℕ) {α : ℚ}
    (ha : 0 < α) (ha' : α < 1) :
    ∃ θ₀ > (0:ℝ), ∀ θ : ℚ, 0 < θ → (θ:ℝ) < θ₀ →
      let p : Parameters := ⟨m,d,α,θ⟩
      (∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ point x 0 p.Δ) ∧
      (∀ x ∈ Ioo (-1:ℝ) 1, 0 < point x 0 p.Δ) ∧
      point (-1) 0 p.Δ = 0 ∧ point 1 0 p.Δ = 0 := by
  let f := linePoly α m - (coordZ α)^m
  let g := (linePoly α m)^d - linePoly α (m*d)
  have ends (x : ℚ) (hx : x = -1 ∨ x = 1) : f.eval (x:ℝ) = 0 ∧ g.eval (x:ℝ) = 0 := by
    simp only [f,g,eval_sub,eval_pow,line_end ha.ne' _ hx,pow_mul,sub_self,and_self]
  have left := ends (-1) (Or.inl rfl)
  have right := ends 1 (Or.inr rfl)
  norm_num only [Rat.cast_neg,Rat.cast_one] at left right
  have ap : 0 < (α:ℝ) := by exact_mod_cast ha
  have small : (α:ℝ) < 1 := by exact_mod_cast ha'
  have curvature (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : f.derivative.derivative.eval x < 0 := by
    have hz : 0 < (coordZ α).eval x := by
      simp [coordZ]
      nlinarith [mul_nonneg ap.le (show 0 ≤ x+1 by linarith [hx.1])]
    have dz : (coordZ α).derivative = C (α:ℝ) := by simp [coordZ]
    have dl : (linePoly α m).derivative = C (slope α m:ℝ)*C (α:ℝ) := by
      simp [linePoly,dz]
    have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    have mm : 0 < ((m-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < m-1)
    simp only [f,derivative_sub,dl,← C_mul,derivative_C,zero_sub,eval_neg,neg_lt_zero,
      derivative_pow,dz,derivative_mul,zero_mul,zero_add,mul_zero,add_zero,
      eval_mul,eval_C,eval_pow]
    positivity
  have ev := positive_secant_gap (by norm_num : (-1:ℝ)<1) f g
    ⟨left.1,right.1,left.2,right.2⟩ curvature
  obtain ⟨θ₀,hθ₀,inside⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (mem_nhdsWithin_of_mem_nhds ev :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ x ∈ Ioo (-1:ℝ) 1, 0 < (f+C θ*g).eval x)
  refine ⟨θ₀,hθ₀,?_⟩
  intro θ θp θs
  let p := Parameters.mk m d α θ
  have scale : 0 < (p.β:ℝ) := by
    have ch : 0 < ((m.choose 2:ℕ):ℝ) := by exact_mod_cast Nat.choose_pos hm
    simp only [p,Parameters.β,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow]
    positivity
  have pos (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < point x 0 p.Δ := by
    have θr : (θ:ℝ) ∈ Ioo (0:ℝ) θ₀ := ⟨by exact_mod_cast θp,θs⟩
    rw [gap_formula]
    exact mul_pos (inv_pos.mpr scale) (by simpa [f,g] using inside θr x hx)
  have ends' (x : ℝ) (hf : f.eval x = 0) (hg : g.eval x = 0) : point x 0 p.Δ = 0 := by
    rw [gap_formula]
    change _*(f.eval x+θ*g.eval x)=0
    simp [hf,hg]
  have hl := ends' (-1) left.1 left.2
  have hr := ends' 1 right.1 right.2
  refine ⟨?_,pos,hl,hr⟩
  intro x hx
  rcases hx.1.eq_or_lt with eq | hx₁
  · simpa [← eq] using hl.ge
  rcases hx.2.eq_or_lt with eq | hx₂
  · simpa [eq] using hr.ge
  exact (pos x ⟨hx₁,hx₂⟩).le

end Waterdrop.Lens
