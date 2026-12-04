module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic

/-! Exact Taylor coefficients and a uniform first-derivative remainder for the
real chord kernel of Appendix C. The spatial profile may be any continuous function. -/

@[expose] public noncomputable section
namespace Waterdrop.ChordKernel
open Complex MeasureTheory Set Filter
open scoped Topology

def kernel (v : ℝ) : ℝ := (1+v^2)⁻¹

private def pole (v : ℝ) : ℂ := ((v:ℂ)-I)⁻¹

/-- The coefficient of the j-th power of the translation of the real kernel. -/
def coefficient (j : ℕ) (v : ℝ) : ℝ := ((((v:ℂ)-I)⁻¹)^(j+1)).im

private theorem away (v : ℝ) : (v:ℂ)-I ≠ 0 := fun eq => by simpa using congrArg im eq

private theorem pole_bound (v : ℝ) : ‖pole v‖≤1 := by
  have h : 1≤‖(v:ℂ)-I‖ := by simpa using abs_im_le_norm ((v:ℂ)-I)
  exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ h)

private theorem pole_im (v : ℝ) : (pole v).im = kernel v := by
  simp [pole,kernel,inv_im,normSq_apply,pow_two,add_comm]

private theorem pole_hasDerivAt (v : ℝ) : HasDerivAt pole (-(pole v)^2) v := by
  have h := (((hasDerivAt_id (v:ℂ)).sub_const I).inv (away v)).comp_ofReal
  apply h.congr_deriv
  simp [pole,div_eq_mul_inv]

theorem coefficient_hasDerivAt (j : ℕ) (v : ℝ) :
    HasDerivAt (coefficient j) (-((j:ℝ)+1)*coefficient (j+1) v) v := by
  have h := (pole_hasDerivAt v).fun_pow (j+1)
  have hp : HasDerivAt (fun x => (pole x)^(j+1)) (-((j:ℂ)+1)*(pole v)^(j+1+1)) v := by
    apply h.congr_deriv
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    ring
  have hi := imCLM.hasFDerivAt.comp_hasDerivAt v hp
  apply hi.congr_deriv
  change (-((j:ℂ)+1)*(pole v)^(j+1+1)).im = _
  rw [show -((j:ℂ)+1) = ((-((j:ℝ)+1):ℝ):ℂ) by push_cast; rfl,im_ofReal_mul]
  rfl

theorem coefficient_eq_iteratedDeriv (j : ℕ) (v : ℝ) :
    coefficient j v = (-1:ℝ)^j * iteratedDeriv j kernel v / j.factorial := by
  have iden (k : ℕ) : iteratedDeriv k kernel =
      fun x => (-1:ℝ)^k*(k.factorial:ℝ)*coefficient k x := by
    induction k with
    | zero => funext x; simpa [coefficient,pole] using (pole_im x).symm
    | succ k ih =>
      funext x
      rw [iteratedDeriv_succ,ih,((coefficient_hasDerivAt k x).const_mul ((-1:ℝ)^k*k.factorial)).deriv,
        Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ]
      ring
  rw [iden]
  have sign : (-1:ℝ)^j*(-1)^j=1 := by rw [← mul_pow]; norm_num
  have fact : (j.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp [fact]
  linear_combination -(coefficient j v)*sign

theorem coefficient_bound (j : ℕ) (v : ℝ) : |coefficient j v| ≤ 1 :=
  (abs_im_le_norm _).trans ((norm_pow ..).le.trans (pow_le_one₀ (norm_nonneg _) (pole_bound v)))

private def remainder (b : ℕ) (v ℓ t : ℝ) : ℂ :=
  ((ℓ:ℂ)*pole v)^b * ((t:ℂ)^b*pole (v-ℓ*t))

private theorem geometric (b : ℕ) (v s : ℝ) :
    pole (v-s) = (∑ j ∈ Finset.range b, (s:ℂ)^j*pole v^(j+1)) +
      (s:ℂ)^b*pole v^b*pole (v-s) := by
  have step : pole (v-s) = pole v+(s:ℂ)*pole v*pole (v-s) := by
    have nz := away (v-s)
    rw [ofReal_sub] at nz
    dsimp only [pole]
    rw [ofReal_sub]
    field_simp [away v,nz]
    ring
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ,pow_succ (s:ℂ),pow_succ (pole v)]
    linear_combination ih + ((s:ℂ)^b*pole v^b)*step

private theorem expansion (b : ℕ) (v ℓ t : ℝ) :
    kernel (v-ℓ*t) - (∑ j ∈ Finset.range b, (ℓ*t)^j*coefficient j v) =
      (remainder b v ℓ t).im := by
  have h := congrArg im (geometric b v (ℓ*t))
  rw [pole_im,add_im,im_sum] at h
  simp only [← ofReal_pow,im_ofReal_mul] at h
  have eqn : (((ℓ*t:ℝ):ℂ)^b*pole v^b*pole (v-ℓ*t)) = remainder b v ℓ t := by
    simp only [remainder,ofReal_mul,mul_pow]
    ring
  rw [ofReal_pow,eqn] at h
  exact sub_eq_iff_eq_add.mpr (h.trans (add_comm ..))

private def remainderSlope (b : ℕ) (v ℓ t : ℝ) : ℂ :=
  ((ℓ:ℂ)*pole v)^b * ((b:ℂ)*(t:ℂ)^(b-1)*pole (v-ℓ*t) +
    (t:ℂ)^b*((ℓ:ℂ)*pole (v-ℓ*t)^2))

private theorem remainder_hasDerivAt (b : ℕ) (v ℓ t : ℝ) :
    HasDerivAt (remainder b v ℓ) (remainderSlope b v ℓ t) t := by
  have d : HasDerivAt (fun t : ℝ => v-ℓ*t) (-ℓ) t := by
    simpa using (hasDerivAt_const t v).fun_sub ((hasDerivAt_id t).const_mul ℓ)
  have p : HasDerivAt (fun t : ℝ => pole (v-ℓ*t)) ((ℓ:ℂ)*pole (v-ℓ*t)^2) t := by
    apply ((pole_hasDerivAt (v-ℓ*t)).scomp t d).congr_deriv
    simp [Complex.real_smul]
  have dt := (hasDerivAt_id t).ofReal_comp.fun_pow b
  apply ((dt.fun_mul p).const_mul (((ℓ:ℂ)*pole v)^b)).congr_deriv
  simp [remainderSlope]

private theorem remainder_bounds (b : ℕ) (v : ℝ) {ℓ t : ℝ}
    (hℓ : ℓ ∈ Icc 0 1) (ht : |t|≤1) :
    ‖remainder b v ℓ t‖≤ℓ^b ∧ ‖remainderSlope b v ℓ t‖≤ℓ^b*((b:ℝ)+1) := by
  have time (k : ℕ) : ‖(t:ℂ)^k‖ ≤ 1 := by
    rw [norm_pow,norm_real,Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg t) ht
  have scale : ‖((ℓ:ℂ)*pole v)^b‖ ≤ ℓ^b := by
    rw [norm_pow,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hℓ.1]
    exact pow_le_pow_left₀ (mul_nonneg hℓ.1 (norm_nonneg _)) (mul_le_of_le_one_right hℓ.1 (pole_bound v)) _
  have shifted : ‖pole (v-ℓ*t)‖ ≤ 1 := pole_bound _
  have first : ‖(b:ℂ)*(t:ℂ)^(b-1)*pole (v-ℓ*t)‖ ≤ b := by
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    exact (mul_le_of_le_one_right (by positivity) shifted).trans (mul_le_of_le_one_right (by positivity) (time _))
  have second : ‖(t:ℂ)^b*((ℓ:ℂ)*pole (v-ℓ*t)^2)‖ ≤ 1 := by
    rw [norm_mul,norm_mul (ℓ:ℂ),norm_pow (pole _),norm_real,Real.norm_eq_abs,abs_of_nonneg hℓ.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_right hℓ.1
      (pow_le_one₀ (norm_nonneg _) shifted)).trans hℓ.2)).trans (time b)
  constructor
  · rw [remainder,norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_right (norm_nonneg _) shifted).trans (time b))).trans scale
  · rw [remainderSlope,norm_mul]
    exact mul_le_mul scale ((norm_add_le ..).trans (add_le_add first second)) (norm_nonneg _)
      (pow_nonneg hℓ.1 b)

/-- Chord readout and its first b matched powers of the input. -/
def readout (W : ℝ → ℝ) (ξ ℓ t : ℝ) : ℝ :=
  ∫ x in (-1:ℝ)..1, W x * kernel (ξ*x-ℓ*t)

def truncatedReadout (b : ℕ) (W : ℝ → ℝ) (ξ ℓ t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range b, (ℓ*t)^j * (∫ x in (-1:ℝ)..1, W x*coefficient j (ξ*x))

private theorem pole_cont : Continuous pole :=
  continuous_iff_continuousAt.mpr fun v => (pole_hasDerivAt v).continuousAt

attribute [local fun_prop] pole_cont

private theorem integral_expansion (b : ℕ) (W : ℝ → ℝ) (hW : Continuous W) (ξ ℓ t : ℝ) :
    readout W ξ ℓ t-truncatedReadout b W ξ ℓ t =
      ∫ x in (-1:ℝ)..1, W x*(remainder b (ξ*x) ℓ t).im := by
  let f := fun x => W x*kernel (ξ*x-ℓ*t)
  let g := fun j x => (ℓ*t)^j*(W x*coefficient j (ξ*x))
  have smooth (j : ℕ) : Continuous (coefficient j) :=
    continuous_iff_continuousAt.mpr fun x => (coefficient_hasDerivAt j x).continuousAt
  have gi (j : ℕ) : Continuous (g j) :=
    continuous_const.mul (hW.mul ((smooth j).comp (continuous_const.mul continuous_id)))
  have fi : Continuous f := hW.mul
    ((continuous_im.comp pole_cont).comp ((continuous_const.mul continuous_id).sub continuous_const) |>.congr
      (fun x => pole_im _))
  have exactSum : truncatedReadout b W ξ ℓ t = ∫ x in (-1:ℝ)..1, ∑ j ∈ Finset.range b, g j x := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => (gi j).intervalIntegrable _ _)]
    simp only [g,truncatedReadout,intervalIntegral.integral_const_mul]
  rw [readout,exactSum,← intervalIntegral.integral_sub (f := f) (fi.intervalIntegrable _ _)
    ((continuous_finsetSum _ (fun j _ => gi j)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  change f x - _ = W x*(remainder b (ξ*x) ℓ t).im
  rw [← expansion,mul_sub,Finset.mul_sum]
  apply congrArg (f x - ·)
  exact Finset.sum_congr rfl fun j _ => by dsimp [g]; ring

/-- For all spatial inputs and one common translation scale, the integrated
Taylor error and its ordinary first derivative have an explicit uniform bound.
The profile can in particular be the coefficient-matching polynomial Tℓ. -/
theorem readout_C1_remainder (b : ℕ) (W : ℝ → ℝ) (hW : Continuous W) (ξ : ℝ)
    {ℓ B : ℝ} (hℓ : ℓ ∈ Icc 0 1) (B0 : 0≤B) (bound : ∀ x ∈ Icc (-1:ℝ) 1, |W x|≤B)
    (t : ℝ) (ht : |t|≤1/2) :
    let E := fun t => readout W ξ ℓ t-truncatedReadout b W ξ ℓ t
    DifferentiableAt ℝ E t ∧ |E t| ≤ 2*B*ℓ^b ∧ |deriv E t| ≤ 2*B*ℓ^b*((b:ℝ)+1) := by
  let V := fun t x => W x*(remainder b (ξ*x) ℓ t).im
  let D := fun t x => W x*(remainderSlope b (ξ*x) ℓ t).im
  let C := B*(ℓ^b*((b:ℝ)+1))
  have contV (u : ℝ) : Continuous (V u) := by
    dsimp only [V,remainder]
    fun_prop (disch := assumption)
  have contD (u : ℝ) : Continuous (D u) := by
    dsimp only [D,remainderSlope]
    fun_prop (disch := assumption)
  have point (u x : ℝ) : HasDerivAt (fun v => V v x) (D u x) u := by
    have h : HasDerivAt (fun v => (remainder b (ξ*x) ℓ v).im) (remainderSlope b (ξ*x) ℓ u).im u :=
      imCLM.hasFDerivAt.comp_hasDerivAt u (remainder_hasDerivAt ..)
    exact h.const_mul _
  have est (x : ℝ) (hx : x ∈ uIoc (-1:ℝ) 1) (u : ℝ) (hu : |u|≤1) :
      ‖V u x‖ ≤ B*ℓ^b ∧ ‖D u x‖≤C := by
    have weight : |W x|≤B := bound x (uIcc_of_le (by norm_num : (-1:ℝ)≤1) ▸ uIoc_subset_uIcc hx)
    obtain ⟨rv,rd⟩ := remainder_bounds b (ξ*x) hℓ hu
    simp only [V,D,C,Real.norm_eq_abs,abs_mul]
    exact ⟨mul_le_mul weight ((abs_im_le_norm _).trans rv) (abs_nonneg _) B0,
      mul_le_mul weight ((abs_im_le_norm _).trans rd) (abs_nonneg _) B0⟩
  have inside : t ∈ Ioo (-1:ℝ) 1 := abs_lt.mp (ht.trans_lt (by norm_num))
  obtain ⟨_,hd⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := V) (F' := D) (μ := volume) (Icc_mem_nhds inside.1 inside.2)
    (Eventually.of_forall fun u => (contV u).aestronglyMeasurable) ((contV t).intervalIntegrable _ _)
    (contD t).aestronglyMeasurable (Eventually.of_forall fun x hx u hu => (est x hx u (abs_le.mpr hu)).2)
    (intervalIntegrable_const (c := C)) (Eventually.of_forall fun x _ u _ => point u x)
  have eqn : (fun u => readout W ξ ℓ u-truncatedReadout b W ξ ℓ u) = (fun u => ∫ x in (-1:ℝ)..1, V u x) :=
    funext (integral_expansion b W hW ξ ℓ)
  dsimp only
  rw [eqn,hd.deriv]
  refine ⟨hd.differentiableAt,?_,?_⟩
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (-1:ℝ)) (b := 1) (fun x hx => (est x hx t (abs_le.mpr ⟨inside.1.le,inside.2.le⟩)).1)
    rw [integral_expansion b W hW ξ ℓ t]
    norm_num [Real.norm_eq_abs] at h
    linarith only [h]
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (-1:ℝ)) (b := 1) (fun x hx => (est x hx t (abs_le.mpr ⟨inside.1.le,inside.2.le⟩)).2)
    norm_num [C,Real.norm_eq_abs] at h
    linarith only [h]

end Waterdrop.ChordKernel
