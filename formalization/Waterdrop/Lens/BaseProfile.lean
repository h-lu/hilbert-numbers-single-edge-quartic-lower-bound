module

public import Waterdrop.Lens.BottomGeometry
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue

/-! Quantitative C² normalization of the undeformed physical graph on [-1,1]. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens
open Polynomial Set
open scoped Polynomial

/-- A second derivative bound controls a polynomial and its slope on the
unit interval centered at zero when both endpoint values vanish. -/
theorem bound_from_second {f : ℝ[X]} {M : ℝ} (hM : 0 ≤ M)
    (ends : f.eval (-1) = 0 ∧ f.eval 1 = 0)
    (bound : ∀ x ∈ Icc (-1:ℝ) 1, |f.derivative.derivative.eval x| ≤ M) :
    ∀ x ∈ Icc (-1:ℝ) 1, |f.eval x| ≤ 4*M ∧ |f.derivative.eval x| ≤ 2*M := by
  let I := Icc (-1:ℝ) 1
  have diameter {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : |y-x| ≤ 2 := by
    exact abs_le.mpr ⟨by linarith [hy.1,hx.2],by linarith [hy.2,hx.1]⟩
  obtain ⟨z,hz,zero⟩ := exists_hasDerivAt_eq_zero (by norm_num : (-1:ℝ)<1)
    f.continuous.continuousOn (ends.1.trans ends.2.symm) (fun x _ => f.hasDerivAt x)
  have lip (p : ℝ[X]) {L : ℝ} (hp : ∀ x ∈ I, |p.derivative.eval x| ≤ L) {x y : ℝ}
      (hx : x ∈ I) (hy : y ∈ I) : |p.eval y-p.eval x| ≤ L*|y-x| := by
    simpa only [Real.norm_eq_abs] using (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (p.hasDerivAt x).differentiableAt)
      (fun x hx => by rw [p.deriv,Real.norm_eq_abs]; exact hp x hx) hx hy
  have slope (x : ℝ) (hx : x ∈ I) : |f.derivative.eval x| ≤ 2*M := by
    have h := lip f.derivative bound (Ioo_subset_Icc_self hz) hx
    rw [zero,sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (diameter (Ioo_subset_Icc_self hz) hx) hM).trans_eq (mul_comm ..))
  intro x hx
  have left : (-1:ℝ) ∈ I := by norm_num [I]
  have h := lip f slope left hx
  rw [ends.1,sub_zero] at h
  refine ⟨h.trans ?_,slope x hx⟩
  calc _ ≤ 2*M*2 := mul_le_mul_of_nonneg_left (diameter left hx) (by positivity)
       _ = _ := by ring

/-- In the manuscript's rational family, one constant times α bounds the
value and the first two ordinary derivative errors simultaneously. -/
theorem baseGraph_C2_rate {m : ℕ} (hm : 2 ≤ m) :
    ∃ C > (0:ℝ), ∀ α : ℚ, 0 < α → α < 1 → ∀ x ∈ Icc (-1:ℝ) 1, ∀ k ≤ 2,
      |iteratedDeriv k (baseGraph m α).eval x - iteratedDeriv k (fun u : ℝ => u^2-1) x| ≤ C*α := by
  let powP : ℝ[X] := X^(m-2)
  obtain ⟨A,cap⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).bddAbove_image
    (powP.derivative.continuous.abs.continuousOn)
  let L := |A|+1
  have lp : 0 < L := by dsimp [L]; positivity
  refine ⟨8*L,by positivity,?_⟩
  intro α ha small
  have ar : 0 < (α:ℝ) := by exact_mod_cast ha
  have a1 : (α:ℝ) < 1 := by exact_mod_cast small
  let model : ℝ[X] := X^2-1
  let f := baseGraph m α-model
  have bc (x : ℚ) (hx : x = -1 ∨ x = 1) : f.eval (x:ℝ) = 0 := by
    simp only [f,baseGraph,model,eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_one,line_end ha.ne' _ hx]
    rcases hx with rfl | rfl <;> norm_num
  have c (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : |f.derivative.derivative.eval x| ≤ 2*L*α := by
    have zi := coord_mem ha hx
    have zi' : (coordZ α).eval x ∈ Icc (0:ℝ) 2 := ⟨by linarith [zi.1],by linarith [zi.2]⟩
    have hl := (convex_Icc (0:ℝ) 2).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun u _ => (powP.hasDerivAt u).differentiableAt)
      (C := L) (fun u hu => by
        rw [powP.deriv,Real.norm_eq_abs]
        exact (cap (mem_image_of_mem _ hu)).trans ((le_abs_self A).trans (lt_add_one _).le))
      (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 2) zi'
    simp only [Real.norm_eq_abs,powP,eval_pow,eval_X,one_pow] at hl
    have dx : |(coordZ α).eval x-1| ≤ α := abs_le.mpr ⟨by linarith [zi.1],by linarith [zi.2]⟩
    have dd : model.derivative.derivative.eval x = 2 := by norm_num [model,derivative_pow]
    rw [show f.derivative.derivative.eval x = 2*(((coordZ α).eval x)^(m-2)-1) by
      simp only [f,derivative_sub,eval_sub,baseGraph_curvature hm ha,dd]; ring,abs_mul]
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hl.trans (mul_le_mul_of_nonneg_left dx lp.le)]
  have bounds := bound_from_second (by positivity : 0 ≤ 2*L*(α:ℝ))
    (f := f) ⟨by simpa using bc (-1) (Or.inl rfl), by simpa using bc 1 (Or.inr rfl)⟩ c
  intro x hx k hk
  have h0 := (bounds x hx).1
  have h1 := (bounds x hx).2
  have h2 := c x hx
  simp only [f,derivative_sub,eval_sub] at h0 h1 h2
  have der (p : ℝ[X]) : deriv p.eval = p.derivative.eval := funext fun u => p.deriv
  have modelE : (fun u : ℝ => u^2-1) = model.eval := by funext u; simp [model]
  rw [modelE]
  interval_cases k <;> simp only [iteratedDeriv_succ,iteratedDeriv_zero,der] <;>
    nlinarith only [h0,h1,h2,mul_pos lp ar]

end Waterdrop.Lens
