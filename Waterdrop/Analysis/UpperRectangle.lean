module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.Tactic

/-! Closing a quadratically decaying holomorphic differential above the real axis. -/

@[expose] public noncomputable section
namespace Waterdrop.UpperHalfPlane
open Complex Filter Set MeasureTheory Bornology Asymptotics
open scoped Topology

/-- A bound outside a bounded set in the complex spatial plane. -/
def QuadraticDecay (f : ℂ → ℂ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ w : ℂ in cobounded ℂ, ‖w‖^2 * ‖f w‖ ≤ C

theorem QuadraticDecay.congr {f g : ℂ → ℂ} (hf : QuadraticDecay f)
    (eqn : f =ᶠ[cobounded ℂ] g) : QuadraticDecay g := by
  obtain ⟨C,pos,bound⟩ := hf
  exact ⟨C,pos,(bound.and eqn).mono fun _ h => h.2 ▸ h.1⟩

theorem QuadraticDecay.sub {f g : ℂ → ℂ} (hf : QuadraticDecay f) (hg : QuadraticDecay g) :
    QuadraticDecay (fun w => f w-g w) := by
  obtain ⟨C,hC,cf⟩ := hf
  obtain ⟨D,hD,dg⟩ := hg
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [cf,dg] with w fw gw
  calc
    _ ≤ ‖w‖^2*(‖f w‖+‖g w‖) := mul_le_mul_of_nonneg_left (norm_sub_le ..) (sq_nonneg _)
    _ ≤ _ := by rw [mul_add]; exact add_le_add fw gw

theorem QuadraticDecay.integrable_axis {f : ℂ → ℂ} (hf : QuadraticDecay f)
    (hc : Continuous (fun x : ℝ => f x)) : Integrable (fun x : ℝ => f x) := by
  obtain ⟨C,_,bound⟩ := hf
  obtain ⟨r,_,large⟩ := hasBasis_cobounded_norm.eventually_iff.mp bound
  apply hc.locallyIntegrable.integrable_of_isBigO_cocompact (g := fun x : ℝ => (1+x^2)⁻¹) _
    (integrable_inv_one_add_sq.integrableAtFilter _)
  rw [← Metric.cobounded_eq_cocompact]
  apply isBigO_iff.mpr
  refine ⟨2*C,hasBasis_cobounded_norm.eventually_iff.mpr ⟨max r 1,trivial,?_⟩⟩
  intro x hx
  have normx : ‖(x:ℂ)‖=‖x‖ := Complex.norm_real x
  change max r 1 ≤ ‖x‖ at hx
  have hx' : r ≤ ‖(x:ℂ)‖ := by rw [normx]; exact (le_max_left r 1).trans hx
  have h := large hx'
  have sq : 1 ≤ x^2 := by
    have a : 1 ≤ |x| := (le_max_right r 1).trans hx
    nlinarith [sq_abs x,sq_nonneg (|x|-1)]
  rw [normx,Real.norm_eq_abs,sq_abs] at h
  rw [Real.norm_eq_abs,abs_of_pos (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr sq) (norm_nonneg (f (x:ℂ)))]

/-- For the rectangle with vertices ±R and ±R+iR, the three non-real sides
together contribute at most 4C/R. The real integral is absolutely convergent. -/
theorem integral_axis_eq_zero {f : ℂ → ℂ} (hf : QuadraticDecay f)
    (hol : ∀ w : ℂ, 0≤w.im → DifferentiableAt ℂ f w) :
    Integrable (fun x : ℝ => f x) ∧ (∫ x : ℝ, f x) = 0 := by
  have hi := hf.integrable_axis (continuous_iff_continuousAt.mpr fun x =>
    (hol x le_rfl).continuousAt.comp continuous_ofReal.continuousAt)
  refine ⟨hi,?_⟩
  obtain ⟨C,_,bound⟩ := hf
  obtain ⟨r,_,large⟩ := hasBasis_cobounded_norm.eventually_iff.mp bound
  have small : ∀ᶠ R : ℝ in atTop, ‖∫ x in -R..R, f (x:ℂ)‖ ≤ (4*C)/R := by
    filter_upwards [eventually_ge_atTop r,eventually_gt_atTop (0:ℝ)] with R hR Rp
    have sides {w : ℂ} (hw : R≤‖w‖) : ‖f w‖ ≤ C/R^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos Rp)).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Rp.le hw 2) (norm_nonneg _)).trans
        (large (hR.trans hw))
    have rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-R,0⟩ ⟨R,R⟩
      (fun w hw => (hol w ((uIcc_of_le Rp.le ▸ hw.2).1)).differentiableWithinAt)
    simp only [ofReal_zero,zero_mul,add_zero,ofReal_neg,smul_eq_mul] at rect
    let top := ∫ x in -R..R, f ((x:ℂ)+(R:ℂ)*I)
    let side := fun (a : ℝ) => ∫ y in (0:ℝ)..R, f ((a:ℂ)+(y:ℂ)*I)
    have eqn : (∫ x in -R..R, f (x:ℂ)) = top - I*side R + I*side (-R) := by
      dsimp only [top,side]
      push_cast
      linear_combination rect
    have topBound : ‖top‖ ≤ (C/R^2)*(2*R) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
        (fun (x : ℝ) _ => sides (w := (x:ℂ)+(R:ℂ)*I) (by
          simpa [abs_of_pos Rp] using abs_im_le_norm ((x:ℂ)+(R:ℂ)*I)))
      simpa [sub_neg_eq_add,abs_of_pos (add_pos Rp Rp),two_mul] using h
    have sideBound (a : ℝ) (ha : |a|=R) : ‖side a‖ ≤ (C/R^2)*R := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R)
        (fun (y : ℝ) _ => sides (w := (a:ℂ)+(y:ℂ)*I) (by
          simpa [ha] using abs_re_le_norm ((a:ℂ)+(y:ℂ)*I)))
      simpa [abs_of_pos Rp] using h
    rw [eqn]
    calc
      _ ≤ ‖top‖+‖I*side R‖+‖I*side (-R)‖ := (norm_add_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)
      _ ≤ (C/R^2)*(2*R)+(C/R^2)*R+(C/R^2)*R := by
        simp only [norm_mul,norm_I,one_mul]
        exact add_le_add (add_le_add topBound (sideBound R (abs_of_pos Rp)))
          (sideBound (-R) (by rw [abs_neg,abs_of_pos Rp]))
      _ = _ := by field_simp; ring
  have vanish : Tendsto (fun R : ℝ => ∫ x in -R..R, f (x:ℂ)) atTop (𝓝 0) :=
    squeeze_zero_norm' small (tendsto_const_nhds.div_atTop tendsto_id)
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) vanish

end Waterdrop.UpperHalfPlane
