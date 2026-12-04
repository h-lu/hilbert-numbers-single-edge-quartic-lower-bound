module

public import Waterdrop.Allocation.RowLimits
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-! The even allocation obtained by rounding the exact optimizing slope.
Uniform budget estimates give ordinary limits along this sequence. -/

@[expose] public noncomputable section
namespace Waterdrop.Allocation.Rounded
open Set Filter BudgetPoint
open scoped Topology

def degree (t : ℕ) := t+1
def order (t : ℕ) := 2*⌊zStar*(degree t:ℝ)/2⌋₊

theorem rounding (t : ℕ) :
    (order t:ℝ)≤zStar*(degree t:ℝ) ∧ zStar*(degree t:ℝ)<(order t:ℝ)+2 := by
  have zp : 0≤zStar := by linarith [zStar_interval.1]
  have nonneg : 0≤zStar*(degree t:ℝ)/2 := by positivity
  have low := Nat.floor_le nonneg
  have high := Nat.lt_floor_add_one (zStar*(degree t:ℝ)/2)
  simp only [order,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> linarith

def point (r : Region) (t : ℕ) : BudgetPoint where
  D := degree t
  m := order t
  region := r
  positive := by dsimp [degree]; omega
  room := by
    have bound := mul_le_mul_of_nonneg_right zStar_interval.2.le (Nat.cast_nonneg (degree t) (α:=ℝ))
    have le : 4*(order t:ℝ)≤degree t := by linarith [(rounding t).1, Nat.cast_nonneg (degree t) (α:=ℝ)]
    exact_mod_cast le

theorem ratio_error (r : Region) (t : ℕ) :
    |(point r t).z-zStar|≤2/(degree t:ℝ) := by
  have dp : 0<(degree t:ℝ) := by simp [degree]; positivity
  change |(order t:ℝ)/degree t-zStar|≤_
  rw [abs_le]
  obtain ⟨lo,hi⟩ := rounding t
  constructor
  · rw [neg_div',le_sub_iff_add_le']
    field_simp
    linarith
  · have upper := (div_le_iff₀ dp).mpr lo
    have e : (0:ℝ)≤2/degree t := by positivity
    linarith

private theorem inverse_limit (C : ℝ) : Tendsto (fun t => C/(degree t:ℝ)) atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)

theorem ratio_limit (r : Region) : Tendsto (fun t => (point r t).z) atTop (𝓝 zStar) := by
  have err : Tendsto (fun t => (point r t).z-zStar) atTop (𝓝 0) :=
    squeeze_zero_norm (by simpa only [Real.norm_eq_abs] using ratio_error r) (inverse_limit 2)
  simpa using err.add (tendsto_const_nhds (x:=zStar))

theorem fit_limit {j : ℕ} {f : BudgetPoint→ℤ} {u : ℝ→ℝ} (r : Region)
    (est : Fits j f (fun x => u x.z)) (cont : ContinuousAt u zStar) :
    Tendsto (fun t => (f (point r t):ℝ)/(degree t:ℝ)^j) atTop (𝓝 (u zStar)) := by
  obtain ⟨C,_,h⟩ := est
  have err : Tendsto (fun t => (f (point r t):ℝ)/(degree t:ℝ)^j-u (point r t).z) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by simpa only [Real.norm_eq_abs,scale,point] using (h (point r t)).2.2) (inverse_limit C)
  simpa only [Function.comp_apply,zero_add,sub_add_cancel] using err.add (cont.tendsto.comp (ratio_limit r))

theorem eventually_le {j : ℕ} {f g : BudgetPoint→ℤ} {u v : ℝ→ℝ} (r : Region)
    (a : Fits j f (fun x => u x.z)) (b : Fits j g (fun x => v x.z))
    (cu : ContinuousAt u zStar) (cv : ContinuousAt v zStar) (strict : u zStar<v zStar) :
    ∀ᶠ t in atTop, f (point r t)≤g (point r t) := by
  filter_upwards [(fit_limit r a cu).eventually_lt (fit_limit r b cv) strict] with t h
  have dp : 0<(degree t:ℝ) := by simp [degree]; positivity
  have le := (div_lt_div_iff_of_pos_right (pow_pos dp j)).mp h
  exact_mod_cast le.le

theorem quartic_lipschitz (p : Certificate.Quartic) :
    ∃ B≥0, ∀ x∈Icc (0:ℝ) 1, ∀ y∈Icc (0:ℝ) 1, |p.value x-p.value y|≤B*|x-y| := by
  have cont : Continuous p.slope.value := continuous_iff_continuousAt.mpr fun x =>
    (p.slope.hasDerivAt x).continuousAt
  obtain ⟨M,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).bddAbove_image cont.abs.continuousOn
  refine ⟨|M|,abs_nonneg _,fun x hx y hy => ?_⟩
  simpa only [Real.norm_eq_abs] using (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f:=p.value) (fun z _ => (p.hasDerivAt z).differentiableAt)
    (fun z hz => by rw [(p.hasDerivAt z).deriv,Real.norm_eq_abs]; exact (b (mem_image_of_mem _ hz)).trans (le_abs_self _))
    hy hx

end Waterdrop.Allocation.Rounded
