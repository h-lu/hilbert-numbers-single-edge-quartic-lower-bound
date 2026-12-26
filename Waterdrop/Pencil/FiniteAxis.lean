module

public import Waterdrop.Pencil.AxisReference
public import Mathlib.Topology.Algebra.Module.Cardinality

/-! Exact comparison of the rational bottom-edge integral and the regularized
reference at finite cutoff. Fixed real nodes are included by continuity. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Complex Set ResidueWeights
open scoped Polynomial

private theorem read_eval {K : Type*} [CommRing K] (p : K[X][X]) (x t : K) :
    RealAxis.readPoint x t p = (p.eval (C t)).eval x := by
  induction p using Polynomial.induction_on' with
  | add _ _ ih₁ ih₂ => simp [ih₁,ih₂]
  | monomial i a => simp [RealAxis.readPoint]

private theorem nodal_real (n : ℕ) (τ : ℝ) :
    lift (nodal (Finset.range n) (fixedNode n τ)) = nodePolynomial n τ := lift_nodal ..

def axisTrace (n s L : ℕ) (η γ τ c : ℝ) (R : ℝ[X]) (G : ℂ[X]) (t x : ℝ) : ℝ :=
  RealAxis.readPoint x t (bottomNumerator n s L η γ τ c R G) / normSq ((pencilAt n s η γ τ t).eval (x:ℂ))

def tailNumerator (n L b : ℕ) (τ : ℝ) (R : ℂ[X]) : ℂ[X] :=
  (R*(nodePolynomial n τ)^b) /ₘ (lift (fixedDivisor n L τ))

theorem tailNumerator_clear (n : ℕ) {L b : ℕ} (hb : L+1 ≤ b) (τ : ℝ) (R : ℂ[X]) :
    lift (fixedDivisor n L τ)*tailNumerator n L b τ R = R*(nodePolynomial n τ)^b := by
  let B := lift (fixedDivisor n L τ)
  have mon : B.Monic := ((nodal_monic.pow L).mul nodal_monic).map _
  have divides : B ∣ R*(nodePolynomial n τ)^b :=
    dvd_mul_of_dvd_right ((fixedDivisor_dvd_power n L τ).trans (pow_dvd_pow _ hb)) R
  obtain ⟨q,eqn⟩ := divides
  change B*((R*(nodePolynomial n τ)^b)/ₘ B) = _
  rw [eqn,mul_divByMonic_cancel_left q mon]

/-- The two terms of (C.1) with the removable factor B cancelled. -/
def axisRemainder (n s L b : ℕ) (η γ τ c : ℝ) (R : ℂ[X]) (t : ℝ) (w : ℂ) : ℂ :=
  let A := nodePolynomial n τ
  let F := fixedPoly n s η γ τ
  let p := pencilAt n s η γ τ t
  (t:ℂ)^b*(tailNumerator n L b τ R).eval w/(F.eval w^b*p.eval w) +
    I*((c*t^(L-1):ℝ):ℂ)*((t:ℂ)*(A.eval w*F.derivative.eval w-A.derivative.eval w*F.eval w)/(F.eval w*p.eval w))

/-- At regular spatial points the cleared rational tail is the complex
difference of the original differential and its reference. -/
theorem periodForm_sub_reference {n s L b : ℕ} {η γ τ : ℝ} (hb : L+1 ≤ b)
    (R G : ℂ[X]) (c t : ℝ) (w : ℂ)
    (inv : lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*G-1)
    (bw : (lift (fixedDivisor n L τ)).eval w ≠ 0) (fw : (fixedPoly n s η γ τ).eval w ≠ 0)
    (pw : (pencilAt n s η γ τ t).eval w ≠ 0) :
    periodForm n s L η γ τ t c R G w - axisReference n s L b η γ τ c R G t w =
      axisRemainder n s L b η γ τ c R t w := by
  let B := lift (fixedDivisor n L τ)
  let F := fixedPoly n s η γ τ
  let A := nodePolynomial n τ
  let P := pencilAt n s η γ τ t
  have h := axisReference_difference hb R G c t w inv bw fw pw
  have cancel := congrArg (eval w) (tailNumerator_clear n hb τ R)
  simp only [eval_mul,eval_pow] at cancel
  have same : (t:ℂ)^b*R.eval w*A.eval w^b/(B.eval w*F.eval w^b*P.eval w) =
      (t:ℂ)^b*(tailNumerator n L b τ R).eval w/(F.eval w^b*P.eval w) := by
    dsimp only [B,F,A,P]
    rw [mul_assoc,← cancel]
    field_simp [bw,fw,pw]
  rw [same] at h
  exact h

private theorem trace_at_regular {n s L : ℕ} {η γ τ c t : ℝ} (R : ℝ[X]) (G : ℂ[X])
    (inv : lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*G-1) (x : ℝ)
    (bw : (fixedDivisor n L τ).eval x ≠ 0) (pw : (pencilAt n s η γ τ t).eval (x:ℂ) ≠ 0) :
    let B := lift (fixedDivisor n L τ)
    let A := nodePolynomial n τ
    let p := pencilAt n s η γ τ t
    let J := (HermiteJet.jet B A G (lift R) L).eval (C (t:ℂ))
    axisTrace n s L η γ τ c R G t x = ((lift R).eval (x:ℂ)/(B.eval (x:ℂ)*p.eval (x:ℂ)) -
      J.eval (x:ℂ)/B.eval (x:ℂ) + I*((c*t^(L-1):ℝ):ℂ)*(p.derivative.eval (x:ℂ)/p.eval (x:ℂ))).im := by
  let A := nodal (Finset.range n) (fixedNode n τ)
  let F := fixedPoly n s η γ τ
  let B := fixedDivisor n L τ
  have pval : (pencilAt n s η γ τ t).eval (x:ℂ) = F.eval (x:ℂ)-(t:ℂ)*(↑(A.eval x):ℂ) := by
    rw [pencilAt_eq_linear,eval_sub,eval_mul,eval_C,← nodal_real,eval_lift]
  have derivP : (pencilAt n s η γ τ t).derivative.eval (x:ℂ) =
      F.derivative.eval (x:ℂ)-(t:ℂ)*(↑(A.derivative.eval x):ℂ) := by
    rw [pencilAt_eq_linear,derivative_sub,derivative_C_mul,eval_sub,eval_mul,eval_C,← nodal_real,eval_derivative_lift]
  have mon : B.Monic := (nodal_monic.pow L).mul nodal_monic
  have power : B ∣ A^(L+1) := by
    rw [pow_succ]; exact mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset ..))
  have eqn := RealAxis.real_axis_identity R c L mon inv power x t bw (pval ▸ pw)
  dsimp only at eqn ⊢
  rw [RealAxis.read_speed] at eqn
  simpa only [axisTrace,bottomNumerator,pval,derivP,eval_lift,← nodal_real,A,F,B,mul_div_assoc,read_eval] using eqn

private theorem axisTrace_continuous {n s L : ℕ} {η γ τ c t : ℝ} (R : ℝ[X]) (G : ℂ[X])
    (away : ∀ x : ℝ, (pencilAt n s η γ τ t).eval (x:ℂ) ≠ 0) : Continuous (axisTrace n s L η γ τ c R G t) :=
  ((RealAxis.continuous_readPoint _).comp (continuous_id.prodMk continuous_const)).div
    (continuous_normSq.comp ((pencilAt n s η γ τ t).continuous.comp continuous_ofReal))
    (fun w => (normSq_pos.mpr (away w)).ne')

private theorem axisReference_continuous {n s L b : ℕ} {η γ τ c : ℝ} (R G : ℂ[X]) (t : ℂ)
    (stable : ∀ x : ℝ, (fixedPoly n s η γ τ).eval (x:ℂ) ≠ 0) :
    Continuous (fun w : ℝ => axisReference n s L b η γ τ c R G t w) :=
  continuous_iff_continuousAt.mpr fun w =>
    (StableReference.form_analyticAt _ _ _ _ _ _ _ _ _ (stable w)).continuousAt.comp continuous_ofReal.continuousAt

/-- On all real spatial points, including the fixed Hermite nodes, the
difference is the imaginary part of the regular tail in (C.1). -/
theorem axisTrace_sub_reference {n s L b : ℕ} {η γ τ : ℝ} (hb : L+1 ≤ b) (c t : ℝ)
    (R : ℝ[X]) (G : ℂ[X]) (inv : lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*G-1)
    (stable : ∀ x : ℝ, (fixedPoly n s η γ τ).eval (x:ℂ) ≠ 0)
    (away : ∀ x : ℝ, (pencilAt n s η γ τ t).eval (x:ℂ) ≠ 0) (x : ℝ) :
    axisTrace n s L η γ τ c R G t x - (axisReference n s L b η γ τ c (lift R) G t x).im =
      (axisRemainder n s L b η γ τ c (lift R) t x).im := by
  let B := fixedDivisor n L τ
  let F := fixedPoly n s η γ τ
  let A := nodePolynomial n τ
  let P := pencilAt n s η γ τ t
  have poly (q : ℂ[X]) : Continuous (fun w : ℝ => q.eval (w:ℂ)) := q.continuous.comp continuous_ofReal
  have lhs := axisTrace_continuous (L := L) (c := c) R G away
  have ref := continuous_im.comp (axisReference_continuous (L := L) (b := b) (c := c) (lift R) G t stable)
  have rem : Continuous (fun w : ℝ => (axisRemainder n s L b η γ τ c (lift R) t w).im) := by
    apply continuous_im.comp
    exact ((continuous_const.mul (poly _)).div (((poly F).pow b).mul (poly P))
      (fun w => mul_ne_zero (pow_ne_zero b (stable w)) (away w))).add
      (continuous_const.mul ((continuous_const.mul (((poly A).mul (poly F.derivative)).sub
        ((poly A.derivative).mul (poly F)))).div ((poly F).mul (poly P)) (fun w => mul_ne_zero (stable w) (away w))))
  have mon : B.Monic := (nodal_monic.pow L).mul nodal_monic
  have dense := (finite_setOfPred_isRoot mon.ne_zero).countable.dense_compl ℝ
  apply congrFun (Continuous.ext_on dense (lhs.sub ref) rem ?_) x
  intro w (bw : B.eval w ≠ 0)
  have cb : (lift B).eval (w:ℂ) ≠ 0 := by rw [eval_lift]; exact ofReal_ne_zero.mpr bw
  have h := periodForm_sub_reference hb (lift R) G c t (w:ℂ) inv cb (stable w) (away w)
  change axisTrace n s L η γ τ c R G t w - _ = _
  rw [trace_at_regular R G inv w bw (away w)]
  simpa only [sub_im,periodForm,Function.comp_apply] using congrArg im h

/-- The M factor in the numerator is the exact pullback Jacobian. -/
theorem bottom_integral_eq (n s L : ℕ) (η γ τ c : ℝ) (R : ℝ[X]) (G : ℂ[X]) (M : ℕ)
    {Vb Sb : ℚ[X][X]} (hV : ∀ x t : ℝ, RealAxis.evalRat Vb x t =
      M*RealAxis.readPoint (M*x) t (bottomNumerator n s L η γ τ c R G))
    (hS : ∀ x t : ℝ, RealAxis.evalRat Sb x t = normSq ((pencilAt n s η γ τ t).eval ((M*x:ℝ):ℂ))) (t : ℝ) :
    (∫ x in (-1:ℝ)..1, RealAxis.evalRat Vb x t / RealAxis.evalRat Sb x t) =
      ∫ w in -(M:ℝ)..(M:ℝ), axisTrace n s L η γ τ c R G t w := by
  simp_rw [hV,hS,mul_div_assoc]
  change (∫ x in (-1:ℝ)..1, (M:ℝ)*axisTrace n s L η γ τ c R G t (M*x)) = _
  rw [intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul,mul_neg,mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (axisTrace n s L η γ τ c R G t) (a := (-1:ℝ)) (b := 1) (M:ℝ)

/-- Subtracting the actual reference polynomial from the physical-coordinate
edge integral leaves exactly the finite integral of the regular tail. -/
theorem finite_bottom_comparison {n s L b : ℕ} {η γ τ c : ℝ} (hb : L+1 ≤ b)
    (R : ℝ[X]) (G : ℂ[X]) (inv : lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*G-1)
    (stable : ∀ x : ℝ, (fixedPoly n s η γ τ).eval (x:ℂ) ≠ 0) (M : ℕ)
    {Vb Sb : ℚ[X][X]} (hV : ∀ x t : ℝ, RealAxis.evalRat Vb x t =
      M*RealAxis.readPoint (M*x) t (bottomNumerator n s L η γ τ c R G))
    (hS : ∀ x t : ℝ, RealAxis.evalRat Sb x t = normSq ((pencilAt n s η γ τ t).eval ((M*x:ℝ):ℂ)))
    {Cₘ : ℝ[X]} (read : ∀ t : ℝ, Cₘ.eval t =
      (∫ x in -(M:ℝ)..(M:ℝ), axisReference n s L b η γ τ c (lift R) G t x).im)
    (t : ℝ) (away : ∀ x : ℝ, (pencilAt n s η γ τ t).eval (x:ℂ) ≠ 0) :
    (∫ x in (-1:ℝ)..1, RealAxis.evalRat Vb x t / RealAxis.evalRat Sb x t) - Cₘ.eval t =
      ∫ w in -(M:ℝ)..(M:ℝ), (axisRemainder n s L b η γ τ c (lift R) t w).im := by
  let f := fun w : ℝ => axisReference n s L b η γ τ c (lift R) G t w
  have cont : Continuous f := axisReference_continuous _ _ _ stable
  have imint : (∫ x in -(M:ℝ)..(M:ℝ), f x).im = ∫ x in -(M:ℝ)..(M:ℝ), (f x).im :=
    (intervalIntegral.intervalIntegral_im (cont.intervalIntegrable _ _)).symm
  have ti := (axisTrace_continuous (L := L) (c := c) R G away).intervalIntegrable (-(M:ℝ)) (M:ℝ) (μ := MeasureTheory.volume)
  have ri : IntervalIntegrable (fun x => (f x).im) MeasureTheory.volume (-(M:ℝ)) (M:ℝ) :=
    (continuous_im.comp cont).intervalIntegrable _ _
  rw [bottom_integral_eq _ _ _ _ _ _ _ _ _ M hV hS t,read,imint,← intervalIntegral.integral_sub ti ri]
  exact intervalIntegral.integral_congr (fun w _ => axisTrace_sub_reference hb c t R G inv stable away w)

end Waterdrop.Pencil
