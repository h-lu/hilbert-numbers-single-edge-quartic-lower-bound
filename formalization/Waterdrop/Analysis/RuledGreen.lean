module

public import Waterdrop.Analysis.RuledForm

/-! Green's formula on the image of a ruled strip. The change of variables
is used on the open rectangle, so collapse of a side and identification of
the two ends are allowed. -/

@[expose] public noncomputable section
namespace Waterdrop.RuledGreen
open Set Filter MeasureTheory
open scoped ContDiff Topology

def rect (a b : ℝ) : Set XY := Icc (0:ℝ) 1 ×ˢ Icc a b
def inner (a b : ℝ) : Set XY := Ioo (0:ℝ) 1 ×ˢ Ioo a b

theorem inner_sub (a b : ℝ) : inner a b⊆rect a b :=
  Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-- For nonnegative orientation the signed line integral equals the integral
of the physical curl against Lebesgue area on the image. -/
theorem integral_curl (w : Form) (C V : ℝ→XY) {a b : ℝ} (ab : a≤b)
    (c : ∀ t∈Icc a b, ContDiffAt ℝ ω C t) (v : ∀ t∈Icc a b, ContDiffAt ℝ ω V t)
    (form : ∀ q∈rect a b, ContDiffAt ℝ ω w.P (fill C V q) ∧ ContDiffAt ℝ ω w.Q (fill C V q))
    (pos : ∀ q∈inner a b, 0≤det2 (V q.2) (tangent C V q))
    (injective : InjOn (fill C V) (inner a b))
    (seam : ∀ s∈Icc (0:ℝ) 1, side w C V (s,a)=side w C V (s,b)) :
    (∫ z in fill C V '' inner a b, w.curl z) =
      (∫ t in a..b, edge w C V (1,t))-(∫ t in a..b, edge w C V (0,t)) := by
  let P := edge w C V
  let Q := fun q => -side w C V q
  have sP (q : XY) (hq : q∈rect a b) : ContDiffAt ℝ ω P q :=
    w.smooth_read (form q hq).1 (form q hq).2 (full_fill C V (c _ hq.2) (v _ hq.2))
      (full_tangent C V (c _ hq.2) (v _ hq.2))
  have sS (q : XY) (hq : q∈rect a b) : ContDiffAt ℝ ω (side w C V) q :=
    w.smooth_read (form q hq).1 (form q hq).2 (full_fill C V (c _ hq.2) (v _ hq.2))
      ((v _ hq.2).comp q contDiffAt_snd)
  have sQ (q : XY) (hq : q∈rect a b) : ContDiffAt ℝ ω Q q := (sS q hq).neg
  let D := fun q => fderiv ℝ P q ex+fderiv ℝ Q q ey
  have convertD (q : XY) (hq : q∈rect a b) : D q=w.curl (fill C V q)*det2 (V q.2) (tangent C V q) := by
    have neg := ((sS q hq).differentiableAt (by simp)).hasFDerivAt.neg.fderiv
    change fderiv ℝ P q ex+fderiv ℝ (-side w C V) q ey=_
    rw [neg]
    exact pullback_curl w C V (c _ hq.2) (v _ hq.2) (form q hq).1 (form q hq).2
  have cont : ContinuousOn D (rect a b) := by
    intro q hq
    exact (((sP q hq).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).add
      (((sQ q hq).continuousAt_fderiv (by simp)).clm_apply continuousAt_const) |>.continuousWithinAt
  have eqrect : Icc ((0:ℝ),a) (1,b)=rect a b := Icc_prod_eq _ _
  have closed := integral_divergence_prod_Icc_of_hasFDerivAt_of_le P Q (fderiv ℝ P) (fderiv ℝ Q)
    (0,a) (1,b) ⟨zero_le_one,ab⟩
    (fun q hq => (sP q (eqrect ▸ hq)).continuousAt.continuousWithinAt)
    (fun q hq => (sQ q (eqrect ▸ hq)).continuousAt.continuousWithinAt)
    (fun q hq => ((sP q (inner_sub a b hq)).differentiableAt (by simp)).hasFDerivAt)
    (fun q hq => ((sQ q (inner_sub a b hq)).differentiableAt (by simp)).hasFDerivAt)
    (eqrect.symm ▸ cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
  have sides : (∫ s in 0..1, Q (s,b))=∫ s in 0..1, Q (s,a) :=
    intervalIntegral.integral_congr fun s hs => congrArg Neg.neg (seam s (uIcc_of_le (zero_le_one : (0:ℝ)≤1) ▸ hs)).symm
  change (∫ q in Icc ((0:ℝ),a) (1,b), D q)=((_ - _) + _) - _ at closed
  rw [eqrect,sides,sub_self,zero_add] at closed
  have ae : inner a b =ᵐ[volume] rect a b :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have measurable : MeasurableSet (inner a b) := measurableSet_Ioo.prod measurableSet_Ioo
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurable
    (fun q hq => ((full_fill C V (c _ (inner_sub a b hq).2) (v _ (inner_sub a b hq).2)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) injective]
  apply Eq.trans (setIntegral_congr_fun measurable (g := D) ?_) ((setIntegral_congr_set ae).trans closed)
  intro q hq
  change |(fderiv ℝ (fill C V) q).det| • w.curl (fill C V q)=D q
  rw [convertD q (inner_sub a b hq),fill_det C V (c _ (inner_sub a b hq).2) (v _ (inner_sub a b hq).2),
    abs_of_nonneg (pos q hq),smul_eq_mul,mul_comm]

end Waterdrop.RuledGreen
