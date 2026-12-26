module

public import Waterdrop.Algebra.SimpleFractions
public import Waterdrop.Pencil.ContourIntegral

/-! Integrate a simple rational fraction on (2.1) by polynomial division
and the two computed Cauchy kernel periods. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Complex Polynomial Filter Set MeasureTheory
open scoped Polynomial

def contourIntegral (K : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ x in (-1:ℝ)..1, f (contour K x)*deriv (contour K) x

theorem polynomial_period (K : ℝ) (p : ℂ[X]) : contourIntegral K p.eval = 0 := by
  obtain ⟨Q,hQ⟩ := SimpleFractions.polynomial_primitive p
  have df (x : ℝ) : HasDerivAt (fun x => Q.eval (contour K x)) (p.eval (contour K x)*deriv (contour K) x) x := by
    simpa only [hQ,Function.comp_apply] using! (Q.hasDerivAt (contour K x)).comp x ((contour_smooth K).differentiable (by simp) x).hasDerivAt
  have integrable : Continuous (fun x => p.eval (contour K x)*deriv (contour K) x) :=
    (p.continuous.comp (contour_smooth K).continuous).mul ((contour_smooth K).continuous_deriv (by simp))
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => df x) (integrable.intervalIntegrable (-1) 1)).trans
    (by rw [contour_closed,sub_self])

def interiorRoots (K : ℝ) (p : ℂ[X]) : Finset ℂ := by
  classical
  exact p.roots.toFinset.filter (· ∈ teardropInterior K)

/-- The residue theorem on the polynomial contour when all roots are simple
and each is in the stated interior or strictly below the real axis. -/
theorem simple_period {K : ℝ} (hK : 0<K) (p H : ℂ[X]) (hp : p ≠ 0)
    (simple : ∀ z, p.IsRoot z → p.derivative.eval z ≠ 0)
    (places : ∀ z, p.IsRoot z → z ∈ teardropInterior K ∨ z.im < 0) :
    contourIntegral K (fun w => H.eval w/p.eval w) =
      2*(Real.pi:ℂ)*I*∑ z ∈ interiorRoots K p, H.eval z/p.derivative.eval z := by
  classical
  obtain ⟨Q,partialEq⟩ := SimpleFractions.decompose p H hp simple
  let S := p.roots.toFinset
  let r := fun z : ℂ => H.eval z/p.derivative.eval z
  let base := fun x => Q.eval (contour K x)*deriv (contour K) x
  let terms := fun z x => r z*cauchyKernel K z x
  have root (z : ℂ) (hz : z ∈ S) : p.IsRoot z := (mem_roots hp).mp (Multiset.mem_toFinset.mp hz)
  have away (x : ℝ) (hx : x ∈ uIcc (-1:ℝ) 1) : p.eval (contour K x) ≠ 0 := by
    intro hit
    rcases places (contour K x) hit with inside|below
    · exact contour_not_interior K x inside
    · exact (contour_height (by simpa [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] using hx) K).not_gt below
  have step : contourIntegral K (fun w => H.eval w/p.eval w) =
      ∫ x in (-1:ℝ)..1, base x + ∑ z ∈ S, terms z x := by
    apply intervalIntegral.integral_congr
    intro x hx
    change H.eval (contour K x)/p.eval (contour K x)*_ = _
    rw [partialEq _ (away x hx),add_mul,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by dsimp [terms,r,cauchyKernel]; ring
  have iBase : IntervalIntegrable base volume (-1) 1 :=
    ((Q.continuous.comp (contour_smooth K).continuous).mul
      ((contour_smooth K).continuous_deriv (by simp))).intervalIntegrable (-1) 1
  have iTerms (z : ℂ) (hz : z ∈ S) : IntervalIntegrable (terms z) volume (-1) 1 :=
    (cauchyKernel_integrable (z := z) (fun x hx eq => away x hx (eq ▸ root z hz))).const_mul (r z)
  have kernel (z : ℂ) (hz : z ∈ S) : (∫ x in (-1:ℝ)..1, terms z x) =
      if z ∈ teardropInterior K then 2*(Real.pi:ℂ)*I*r z else 0 := by
    simp only [terms,intervalIntegral.integral_const_mul]
    by_cases h : z ∈ teardropInterior K
    · rw [ite_eq_left h,contour_integral_inside hK h,mul_comm]
    · rw [ite_eq_right h,contour_integral_below K ((places z (root z hz)).resolve_left h),mul_zero]
  have isum : IntervalIntegrable (fun x => ∑ z ∈ S, terms z x) volume (-1) 1 := by
    have eq : (∑ i ∈ S, terms i) = fun x => ∑ i ∈ S, terms i x := by ext x; rw [Finset.sum_apply]
    rw [← eq]
    exact IntervalIntegrable.sum S iTerms
  rw [step,intervalIntegral.integral_add iBase isum,
    intervalIntegral.integral_finsetSum iTerms]
  have baseZero : (∫ x in (-1:ℝ)..1, base x) = 0 := polynomial_period K Q
  rw [baseZero,zero_add,Finset.sum_congr rfl kernel,← Finset.sum_filter,Finset.mul_sum]
  rfl

/-- Imaginary period of the Hermite-subtracted differential (3.1), after
spatial pole removal. Its value uses only the ordinary residues. -/
theorem corrected_period {K : ℝ} (hK : 0<K) (p B R J : ℂ[X]) (r : ℝ)
    (hp : p ≠ 0) (simple : ∀ z, p.IsRoot z → p.derivative.eval z ≠ 0)
    (places : ∀ z, p.IsRoot z → z ∈ teardropInterior K ∨ z.im<0)
    (clear : B ∣ R-p*J)
    (along : ∀ x ∈ uIcc (-1:ℝ) 1, B.eval (contour K x) ≠ 0)
    (inside : ∀ z ∈ interiorRoots K p, B.eval z ≠ 0) :
    (contourIntegral K (fun w => R.eval w/(B.eval w*p.eval w) - J.eval w/B.eval w +
      I*(r:ℂ)*(p.derivative.eval w/p.eval w))).im =
      2*Real.pi*∑ z ∈ interiorRoots K p, (R.eval z/(B.eval z*p.derivative.eval z)).re := by
  classical
  obtain ⟨H,hH⟩ := clear
  have identity (w : ℂ) : R.eval w-p.eval w*J.eval w = B.eval w*H.eval w := by
    simpa only [eval_sub,eval_mul] using congrArg (eval w) hH
  have avoid (x : ℝ) (hx : x ∈ uIcc (-1:ℝ) 1) : p.eval (contour K x) ≠ 0 := by
    intro hit
    rcases places _ hit with upper|low
    · exact contour_not_interior K x upper
    · exact (contour_height (by simpa [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] using hx) K).not_gt low
  let w := contour K
  let first := fun x => H.eval (w x)/p.eval (w x)*deriv w x
  let corr := fun x => I*(r:ℂ)*(p.derivative.eval (w x)/p.eval (w x))*deriv w x
  have same : contourIntegral K (fun z => R.eval z/(B.eval z*p.eval z)-J.eval z/B.eval z+
      I*(r:ℂ)*(p.derivative.eval z/p.eval z)) = ∫ x in (-1:ℝ)..1, first x + corr x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have reg : R.eval (w x)/(B.eval (w x)*p.eval (w x))-J.eval (w x)/B.eval (w x) = H.eval (w x)/p.eval (w x) := by
      have b : B.eval (w x) ≠ 0 := along x hx
      have pp : p.eval (w x) ≠ 0 := avoid x hx
      field_simp [b,pp]
      linear_combination identity (w x)
    change (_ + _) * deriv w x = first x + corr x
    rw [reg,add_mul]
  have cont (q : ℂ[X]) : Continuous (fun x => q.eval (w x)) := q.continuous.comp (contour_smooth K).continuous
  have ratio (q : ℂ[X]) : ContinuousOn (fun x => q.eval (w x)/p.eval (w x)) (uIcc (-1:ℝ) 1) :=
    (cont q).continuousOn.div (cont p).continuousOn avoid
  have velocity : Continuous (deriv w) := (contour_smooth K).continuous_deriv (by simp)
  have fi : IntervalIntegrable first volume (-1) 1 := ((ratio H).mul velocity.continuousOn).intervalIntegrable
  have ci : IntervalIntegrable corr volume (-1) 1 :=
    ((continuousOn_const.mul (ratio p.derivative)).mul velocity.continuousOn).intervalIntegrable
  have pc := simple_period hK p H hp simple places
  have fc : (∫ x in (-1:ℝ)..1, first x) = _ := pc
  have cc : (∫ x in (-1:ℝ)..1, corr x).im = 0 :=
    LogPeriod.polynomial_correction p w r (contour_smooth K) (contour_closed K) avoid
  have res (z : ℂ) (hz : z ∈ interiorRoots K p) : H.eval z/p.derivative.eval z = R.eval z/(B.eval z*p.derivative.eval z) := by
    have atRoot : p.eval z = 0 := (mem_roots hp).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
    have id := identity z
    rw [atRoot,zero_mul,sub_zero] at id
    rw [id]
    exact (mul_div_mul_left _ _ (inside z hz)).symm
  rw [same,intervalIntegral.integral_add fi ci,add_im,fc,cc,add_zero]
  simp [Complex.mul_re,Complex.mul_im,Complex.re_sum]
  rw [Finset.sum_congr rfl (fun z hz => congrArg re (res z hz))]

end Waterdrop.Pencil
