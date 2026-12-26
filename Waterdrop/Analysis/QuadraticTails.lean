module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

/-! One integer cutoff for both improper real-axis tails of a parameterized
complex differential, including the derivative of their actual integral. -/

@[expose] public noncomputable section
namespace Waterdrop.QuadraticTails
open MeasureTheory Filter Set Complex Bornology
open scoped Topology

private theorem derivative_measurable (f : ℝ → ℝ → ℂ) (meas : ∀ v, Measurable (f v))
    {μ : Measure ℝ} {t : ℝ} (diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun v => f v x) t) :
    AEStronglyMeasurable (fun x => deriv (fun v => f v x) t) μ := by
  let u (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have towards : Tendsto u atTop (𝓝[≠] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall (fun n => by change 1/((n:ℝ)+1) ≠ 0; positivity)⟩
  apply aestronglyMeasurable_of_tendsto_ae (f := fun n x => (u n)⁻¹ • (f (t+u n) x - f t x)) atTop
    (fun n => (((meas (t+u n)).fun_sub (meas t)).fun_const_smul (u n)⁻¹).aestronglyMeasurable)
  filter_upwards [diff] with x hx
  exact hx.hasDerivAt.tendsto_slope_zero.comp towards

private theorem half_axis (f : ℝ → ℝ → ℂ) (meas : ∀ t, Measurable (f t)) {M c : ℝ} (hM : 0<M)
    (bound : ∀ x ∈ Ioi M, ∀ t : ℝ, |t|≤1 →
      DifferentiableAt ℝ (fun v => f v x) t ∧
      x^2*‖f t x‖≤c ∧ x^2*‖deriv (fun v => f v x) t‖≤c) (t : ℝ) (ht : |t|<1) :
    let F := fun v => ∫ x in Ioi M, f v x
    DifferentiableAt ℝ F t ∧ ‖F t‖≤c/M ∧ ‖deriv F t‖≤c/M := by
  let μ := volume.restrict (Ioi M)
  let g := fun x : ℝ => c*x^(-2:ℝ)
  have gi : Integrable g μ := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hM).const_mul c
  have integral_g : ∫ x, g x ∂μ = c/M := by
    dsimp only [g,μ]
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hM]
    rw [show (-2:ℝ)+1=-1 by norm_num,Real.rpow_neg hM.le,Real.rpow_one]
    ring
  have aeM : ∀ᵐ x ∂μ, x ∈ Ioi M := ae_restrict_mem measurableSet_Ioi
  have point {x y : ℝ} (hx : x ∈ Ioi M) (hy : x^2*y≤c) : y≤g x := by
    have xp := hM.trans hx
    have hy' : y ≤ c/x^2 := (le_div_iff₀ (sq_pos_of_pos xp)).mpr (by simpa only [mul_comm y] using hy)
    simpa [g,Real.rpow_neg xp.le,div_eq_mul_inv] using hy'
  have bounds := aeM.mono (fun x hx (v : ℝ) (hv : v ∈ Icc (-1:ℝ) 1) =>
    point hx (bound x hx v (abs_le.mpr hv)).2.2)
  have vals := aeM.mono (fun x hx => point hx (bound x hx t ht.le).2.1)
  have diff := aeM.mono (fun x hx (v : ℝ) (hv : v ∈ Icc (-1:ℝ) 1) =>
    (bound x hx v (abs_le.mpr hv)).1.hasDerivAt)
  have dmeas := derivative_measurable f meas (aeM.mono (fun x hx => (bound x hx t ht.le).1))
  obtain ⟨_,hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)
    (Eventually.of_forall (fun v => (meas v).aestronglyMeasurable)) (gi.mono' (meas t).aestronglyMeasurable vals)
    dmeas bounds gi diff
  exact ⟨hd.differentiableAt,(norm_integral_le_of_norm_le gi vals).trans_eq integral_g,
    hd.deriv ▸ (norm_integral_le_of_norm_le gi (bounds.mono fun _ h => h t (abs_le.mp ht.le))).trans_eq integral_g⟩

def twoTails (F : ℝ → ℂ → ℂ) (M : ℕ) (t : ℝ) : ℂ :=
  (∫ x : ℝ in Iic (-(M:ℝ)), F t x) + ∫ x : ℝ in Ioi (M:ℝ), F t x

/-- Exact split of the absolutely convergent complex integral at both ends of the cutoff. -/
theorem interval_add_twoTails (F : ℝ → ℂ → ℂ) (M : ℕ) (t : ℝ)
    (hi : Integrable (fun x : ℝ => F t x)) :
    (∫ x in -(M:ℝ)..(M:ℝ), F t (x:ℂ)) + twoTails F M t = ∫ x : ℝ, F t x := by
  unfold twoTails
  rw [add_left_comm,intervalIntegral.integral_interval_add_Ioi hi.integrableOn hi.integrableOn]
  exact intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn

def smallOn (F : ℝ → ℂ → ℂ) (M : ℕ) (T : Set ℝ) (ε : ℝ) : Prop :=
  ∀ t ∈ T, DifferentiableAt ℝ (twoTails F M) t ∧
    ‖twoTails F M t‖<ε ∧ ‖deriv (twoTails F M) t‖<ε

theorem common_cutoff (F : ℝ → ℂ → ℂ) (meas : ∀ t : ℝ, Measurable (fun x : ℝ => F t (x:ℂ)))
    {c : ℝ} (hc : 0<c) (decay : ∀ᶠ w : ℂ in cobounded ℂ, ∀ t : ℝ, |t|≤1 →
      DifferentiableAt ℝ (fun v => F v w) t ∧ ‖w‖^2*‖F t w‖≤c ∧ ‖w‖^2*‖deriv (fun v => F v w) t‖≤c)
    {ε : ℝ} (hε : 0<ε) :
    ∃ M : ℕ, 0<M ∧ ∀ t : ℝ, |t|<1 → DifferentiableAt ℝ (twoTails F M) t ∧
      ‖twoTails F M t‖<ε ∧ ‖deriv (twoTails F M) t‖<ε := by
  obtain ⟨r,_,large⟩ := hasBasis_cobounded_norm.eventually_iff.mp decay
  obtain ⟨M,hM⟩ := exists_nat_gt (max r (2*c/ε))
  have pos : 0<(M:ℝ) := (div_pos (by positivity) hε).trans ((le_max_right ..).trans_lt hM)
  have tol : c/M+c/M<ε := by
    rw [← add_div,div_lt_iff₀ pos]
    have h := (div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt hM)
    linarith
  have apply_at (x : ℝ) (hx : x ∈ Ioi (M:ℝ)) {w : ℂ} (hw : ‖w‖=x) (t : ℝ) (ht : |t|≤1) :
      DifferentiableAt ℝ (fun v => F v w) t ∧ x^2*‖F t w‖≤c ∧ x^2*‖deriv (fun v => F v w) t‖≤c := by
    have h := large (show r≤‖w‖ from hw ▸ (le_max_left ..).trans (hM.le.trans hx.le)) t ht
    simpa only [hw] using h
  refine ⟨M,by exact_mod_cast pos,?_⟩
  intro t ht
  obtain ⟨d₁,v₁,s₁⟩ := half_axis (fun v (x : ℝ) => F v ((-x:ℝ):ℂ)) (fun v => (meas v).comp measurable_neg) pos
    (fun x hx => apply_at x hx (by simp [abs_of_pos (pos.trans hx)])) t ht
  obtain ⟨d₂,v₂,s₂⟩ := half_axis (fun v (x : ℝ) => F v (x:ℂ)) meas pos
    (fun x hx => apply_at x hx (by simp [abs_of_pos (pos.trans hx)])) t ht
  have left (v : ℝ) : (∫ x : ℝ in Ioi (M:ℝ), F v ((-x:ℝ):ℂ)) =
      ∫ x : ℝ in Iic (-(M:ℝ)), F v (x:ℂ) :=
    integral_comp_neg_Ioi (M:ℝ) (fun x : ℝ => F v (x:ℂ))
  simp_rw [left] at d₁ v₁ s₁
  refine ⟨d₁.fun_add d₂,(norm_add_le ..).trans_lt ((add_le_add v₁ v₂).trans_lt tol),?_⟩
  unfold twoTails
  rw [deriv_fun_add d₁ d₂]
  exact (norm_add_le ..).trans_lt ((add_le_add s₁ s₂).trans_lt tol)

end Waterdrop.QuadraticTails
