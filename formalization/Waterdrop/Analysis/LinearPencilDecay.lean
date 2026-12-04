module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic

/-! Uniform estimates for a polynomial numerator over a stable denominator
and one moving pencil factor. The input is real and the spatial variable complex. -/

@[expose] public noncomputable section
namespace Waterdrop.LinearPencilDecay
open Polynomial Complex Filter Set Asymptotics Bornology
open scoped Polynomial Topology

def term (F A H h : ℂ[X]) (e : ℕ) (t : ℝ) (w : ℂ) : ℂ :=
  h.eval (t:ℂ) * (H.eval w / (F.eval w^e * (F.eval w-(t:ℂ)*A.eval w)))

theorem term_hasDerivAt (F A H h : ℂ[X]) (e : ℕ) (t : ℝ) (w : ℂ)
    (fw : F.eval w ≠ 0) (pw : F.eval w-(t:ℂ)*A.eval w ≠ 0) :
    HasDerivAt (fun v : ℝ => term F A H h e v w)
      ((h.derivative.eval (t:ℂ) + h.eval (t:ℂ)*(A.eval w/(F.eval w-(t:ℂ)*A.eval w))) *
        (H.eval w/(F.eval w^e*(F.eval w-(t:ℂ)*A.eval w)))) t := by
  let p := fun z : ℂ => F.eval w-z*A.eval w
  have dp : HasDerivAt p (-A.eval w) (t:ℂ) := by
    simpa only [p,zero_sub] using (hasDerivAt_const (t:ℂ) (F.eval w)).fun_sub (hasDerivAt_mul_const (A.eval w))
  have frac := (hasDerivAt_const (t:ℂ) (H.eval w)).fun_div (dp.const_mul (F.eval w^e)) (mul_ne_zero (pow_ne_zero e fw) pw)
  have dif := ((h.hasDerivAt (t:ℂ)).fun_mul frac).comp_ofReal
  apply dif.congr_deriv
  dsimp only [p]
  field_simp [fw,pw]
  ring

/-- Outside one bounded subset of the complex plane, the value and the
ordinary real input derivative both decay at least quadratically, uniformly
for every |t|≤1. The differentiability assertion excludes a spurious
zero from Lean's total derivative at a singularity. -/
theorem uniform_decay (F A H h : ℂ[X]) (e : ℕ)
    (smaller : A.degree < F.degree) (gap : (X^2*H).degree ≤ (F^(e+1)).degree) :
    ∃ C > (0:ℝ), ∀ᶠ w : ℂ in cobounded ℂ, ∀ t : ℝ, |t|≤1 →
      DifferentiableAt ℝ (fun v => term F A H h e v w) t ∧
      ‖w‖^2*‖term F A H h e t w‖ ≤ C ∧
      ‖w‖^2*‖deriv (fun v => term F A H h e v w) t‖ ≤ C := by
  obtain ⟨c,hc,bound⟩ := isBigO_iff'.mp (isBigO_cobounded_of_degree_le gap)
  have small := (isLittleO_cobounded_of_degree_lt smaller).bound (by norm_num : (0:ℝ)<1/2)
  have fnz : F≠0 := fun z => by simp [z] at smaller
  have nz : ∀ᶠ w : ℂ in cobounded ℂ, F.eval w ≠ 0 := isBounded_def.mp (finite_setOfPred_isRoot fnz).isBounded
  let m := fun t : ℝ => ‖h.eval (t:ℂ)‖ + ‖h.derivative.eval (t:ℂ)‖
  have continuous : Continuous m := (h.continuous.comp continuous_ofReal).norm.add
    (h.derivative.continuous.comp continuous_ofReal).norm
  obtain ⟨t₀,_,maximum⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-1:ℝ)≤1)) continuous.continuousOn
  let B := m t₀+1
  have Bpos : 0<B := by dsimp [B,m]; positivity
  refine ⟨B*(2*c),by positivity,?_⟩
  filter_upwards [bound,small,nz] with w size scale fw
  intro t ht
  let p := F.eval w-(t:ℂ)*A.eval w
  let s := H.eval w/(F.eval w^e*p)
  have mf := maximum (abs_le.mp ht)
  change m t ≤ m t₀ at mf
  have mp : ‖h.eval (t:ℂ)‖+‖h.derivative.eval (t:ℂ)‖ ≤ B := mf.trans (le_add_of_nonneg_right zero_le_one)
  have move : ‖(t:ℂ)*A.eval w‖ ≤ ‖A.eval w‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) ht
  have lower : ‖F.eval w‖ ≤ 2*‖p‖ := by
    have reverse := norm_sub_norm_le (F.eval w) ((t:ℂ)*A.eval w)
    change ‖F.eval w‖-‖(t:ℂ)*A.eval w‖ ≤ ‖p‖ at reverse
    linarith
  have pp : 0<‖p‖ := by linarith [norm_pos_iff.mpr fw]
  have ratio : ‖A.eval w/p‖≤1 := by rw [norm_div,div_le_one pp]; linarith
  have scaled : ‖w‖^2*‖s‖ ≤ 2*c := by
    dsimp only [s]
    rw [norm_div,norm_mul,norm_pow,← mul_div_assoc,div_le_iff₀ (mul_pos (pow_pos (norm_pos_iff.mpr fw) e) pp)]
    simp only [eval_mul,eval_pow,eval_X,norm_mul,norm_pow,pow_succ ‖F.eval w‖ e] at size
    calc
      _ ≤ c*(‖F.eval w‖^e * ‖F.eval w‖) := size
      _ ≤ c*(‖F.eval w‖^e * (2*‖p‖)) := by gcongr
      _ = _ := by ring
  have dif := term_hasDerivAt F A H h e t w fw (norm_pos_iff.mp pp)
  have estimate (v : ℂ) (hv : ‖v‖≤B) : ‖w‖^2*‖v*s‖≤B*(2*c) := by
    rw [norm_mul,mul_left_comm]
    exact mul_le_mul hv scaled (by positivity) Bpos.le
  refine ⟨dif.differentiableAt,estimate _ (by linarith [norm_nonneg (h.derivative.eval (t:ℂ))]),?_⟩
  rw [dif.deriv]
  apply estimate
  apply (norm_add_le ..).trans
  rw [norm_mul]
  change ‖h.derivative.eval (t:ℂ)‖ + ‖h.eval (t:ℂ)‖ * ‖A.eval w / p‖ ≤ B
  linarith only [mp,mul_le_of_le_one_right (norm_nonneg (h.eval (t:ℂ))) ratio]

end Waterdrop.LinearPencilDecay
