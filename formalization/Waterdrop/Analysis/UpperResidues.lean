module

public import Waterdrop.Analysis.UpperRectangle
public import Mathlib.Probability.Distributions.Cauchy

/-! Real-axis integration with finitely many simple non-real poles.
Reflection in the real axis removes each upper pole without changing quadratic decay. -/

@[expose] public noncomputable section
namespace Waterdrop.UpperHalfPlane
open Complex Filter Set MeasureTheory Bornology ProbabilityTheory
open scoped Topology ComplexConjugate NNReal

def reflectedKernel (z w : ℂ) : ℂ := (w-z)⁻¹ - (w-conj z)⁻¹

/-- On the real line the reflected kernel is 2πi times the normalized Cauchy density. -/
theorem integral_reflectedKernel {z : ℂ} (upper : 0<z.im) :
    Integrable (fun x : ℝ => reflectedKernel z x) ∧
      (∫ x : ℝ, reflectedKernel z x) = 2*(Real.pi:ℂ)*I := by
  let b : ℝ≥0 := ⟨z.im,upper.le⟩
  have nz : b ≠ 0 := fun eq => upper.ne' (congrArg (fun a : ℝ≥0 => (a:ℝ)) eq)
  let density := cauchyPDFReal z.re b
  have point : (fun x : ℝ => reflectedKernel z x) =
      fun x => (2*(Real.pi:ℂ)*I)*(density x:ℂ) := by
    funext x
    have formula : density x = Real.pi⁻¹*z.im*((x-z.re)^2+z.im^2)⁻¹ := rfl
    apply Complex.ext <;>
      simp only [reflectedKernel,sub_re,sub_im,Complex.inv_re,Complex.inv_im,ofReal_re,ofReal_im,
        Complex.normSq_apply,conj_re,conj_im,zero_sub,neg_neg,neg_mul_neg,re_mul_ofReal,im_mul_ofReal,
        mul_I_re,mul_I_im,re_ofNat,im_ofNat,zero_mul,neg_zero,sub_self,formula]
    field_simp [Real.pi_ne_zero]
    ring
  rw [point]
  have hi : Integrable (fun x : ℝ => (density x:ℂ)) := (integrable_cauchyPDFReal z.re (γ := b)).ofReal
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,integral_complex_ofReal]
  simp only [density,integral_cauchyPDFReal_eq_one _ nz,ofReal_one,mul_one]

private theorem kernel_decay (z a : ℂ) : QuadraticDecay (fun w => a*reflectedKernel z w) := by
  refine ⟨4*‖a‖*‖z-conj z‖+1,by positivity,hasBasis_cobounded_norm.eventually_iff.mpr
    ⟨2*(‖z‖+1),trivial,?_⟩⟩
  intro w hw
  change 2*(‖z‖+1) ≤ ‖w‖ at hw
  have lower (v : ℂ) (hv : ‖v‖=‖z‖) : ‖w‖≤2*‖w-v‖ ∧ 0<‖w-v‖ := by
    have h := norm_sub_norm_le w v
    rw [hv] at h
    constructor <;> linarith [norm_nonneg z]
  obtain ⟨p,p0⟩ := lower z rfl
  obtain ⟨q,q0⟩ := lower (conj z) (norm_conj z)
  have form : reflectedKernel z w = (z-conj z)/((w-z)*(w-conj z)) := by
    unfold reflectedKernel
    field_simp [norm_pos_iff.mp p0,norm_pos_iff.mp q0]
    ring
  change ‖w‖^2*‖a*reflectedKernel z w‖ ≤ _
  rw [form,norm_mul,norm_div,norm_mul]
  have product := mul_le_mul p q (norm_nonneg _) (by positivity)
  calc
    _ = (‖w‖*‖w‖)/(‖w-z‖*‖w-conj z‖)*(‖a‖*‖z-conj z‖) := by ring
    _ ≤ 4*(‖a‖*‖z-conj z‖) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (div_le_iff₀ (mul_pos p0 q0)).mpr
      linarith only [product]
    _ ≤ _ := by nlinarith

private theorem decay_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, QuadraticDecay (f i)) : QuadraticDecay (fun w => ∑ i ∈ s, f i w) := by
  classical
  choose C pos bound using fun i (hi : i ∈ s) => hf i hi
  let c := fun i => if h : i ∈ s then C i h else 0
  refine ⟨1+∑ i ∈ s, c i,add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun i hi => by simpa [c,hi] using (pos i hi).le)),?_⟩
  have each (i : ι) (hi : i ∈ s) : ∀ᶠ w : ℂ in cobounded ℂ, ‖w‖^2*‖f i w‖ ≤ c i := by
    simpa [c,hi] using bound i hi
  filter_upwards [s.eventually_all.mpr each] with w hw
  calc
    _ ≤ ‖w‖^2*∑ i ∈ s, ‖f i w‖ := mul_le_mul_of_nonneg_left (norm_sum_le ..) (sq_nonneg _)
    _ = ∑ i ∈ s, ‖w‖^2*‖f i w‖ := Finset.mul_sum ..
    _ ≤ ∑ i ∈ s, c i := Finset.sum_le_sum fun i hi => hw i hi
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

/-- The entire real integral of a decaying differential is 2πi times its
upper residues. The regular term can grow at infinity before cancellation. -/
theorem integral_simple_poles (S : Finset ℂ) (r h : ℂ → ℂ)
    (offAxis : ∀ z ∈ S, z.im≠0) (hol : ∀ w : ℂ, 0≤w.im → DifferentiableAt ℂ h w)
    (decay : QuadraticDecay (fun w => h w+∑ z ∈ S, r z/(w-z))) :
    let f := fun w => h w+∑ z ∈ S, r z/(w-z)
    Integrable (fun x : ℝ => f x) ∧
      (∫ x : ℝ, f x) = 2*(Real.pi:ℂ)*I*∑ z ∈ S with 0<z.im, r z := by
  classical
  let U := S.filter (fun z => 0<z.im)
  let v := fun z : ℂ => if 0<z.im then conj z else z
  let g := fun w => h w + ∑ z ∈ S, r z/(w-v z)
  let k := fun z w => r z*reflectedKernel z w
  let f := fun w => h w+∑ z ∈ S, r z/(w-z)
  have split (w : ℂ) : f w = g w + ∑ z ∈ U, k z w := by
    dsimp only [f,g,U]
    rw [add_assoc,Finset.sum_filter,← Finset.sum_add_distrib]
    apply congrArg (h w + ·)
    apply Finset.sum_congr rfl
    intro z _
    by_cases up : 0<z.im <;> simp [k,reflectedKernel,v,up,div_eq_mul_inv]
    ring
  have gh (w : ℂ) (up : 0≤w.im) : DifferentiableAt ℂ g w := by
    apply (hol w up).add
    apply DifferentiableAt.fun_sum
    intro i hi
    have low : (v i).im<0 := by
      by_cases above : 0 < i.im
      · simp [v,above]
      · simpa [v,above] using lt_of_le_of_ne (le_of_not_gt above) (offAxis i hi)
    exact (differentiableAt_const (r i)).div (differentiableAt_id.sub_const _) (sub_ne_zero.mpr
      (fun hit => low.not_ge (hit ▸ up)))
  have kd := decay_sum U k fun z _ => kernel_decay z (r z)
  have gd : QuadraticDecay g := (decay.sub kd).congr (Eventually.of_forall fun w => by
    change f w - _ = g w
    rw [split,add_sub_cancel_right])
  obtain ⟨gi,gz⟩ := integral_axis_eq_zero gd gh
  have ki (z : ℂ) (hz : z ∈ U) : Integrable (fun x : ℝ => k z x) :=
    (integral_reflectedKernel (Finset.mem_filter.mp hz).2).1.const_mul _
  have val (z : ℂ) (hz : z ∈ U) : (∫ x : ℝ, k z x) = 2*(Real.pi:ℂ)*I*r z := by
    rw [show (fun x : ℝ => k z x) = fun x : ℝ => r z*reflectedKernel z x from rfl,
      integral_const_mul,(integral_reflectedKernel (Finset.mem_filter.mp hz).2).2,mul_comm]
  change Integrable (fun x : ℝ => f x) ∧ (∫ x : ℝ, f x) = _
  simp_rw [split]
  have sumI : Integrable (fun x : ℝ => ∑ z ∈ U, k z x) := integrable_finsetSum U ki
  refine ⟨gi.add sumI,?_⟩
  rw [integral_add gi sumI,integral_finsetSum U ki,gz,zero_add,Finset.sum_congr rfl val,← Finset.mul_sum]

end Waterdrop.UpperHalfPlane
