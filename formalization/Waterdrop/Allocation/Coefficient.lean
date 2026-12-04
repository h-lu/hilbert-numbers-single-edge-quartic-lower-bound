module

public import Waterdrop.Certificate.Quartic

/-! Closed, exact real statements about the optimizer in (1.1), and the four
interval comparisons in Appendix F. Rational subdivision certificates use
the same variable and polynomial that occur in the extrema. -/

@[expose] public noncomputable section
namespace Waterdrop.Allocation
open Set Waterdrop.Certificate

def cubic : Quartic := ⟨-52,1006,-6213,12377,0⟩
def triple : Quartic := ⟨8/64,-208/64,2012/64,-8284/64,12377/64⟩
def uniformTwo : Quartic := ⟨0,0,28/64,-68/64,-105/64⟩
def uniformThree : Quartic := ⟨1/64,-44/64,498/64,-1780/64,1505/64⟩
def fourthLeft : Quartic := ⟨0,0,44/64,-212/64,235/64⟩
def fourthRight : Quartic := ⟨8/64,-240/64,2708/64,-13204/64,23755/64⟩

def nodeLimit (z : ℝ) := z*(1-7*z/2)/2
def widthLimit (z : ℝ) := z+z^2/2
def correctedCost (z : ℝ) := (6*z-1)^2/2

theorem triple_identity (z : ℝ) : triple.value z =
    nodeLimit z * (widthLimit z + nodeLimit z/4) -
      correctedCost z * nodeLimit z + (correctedCost z)^2/2 := by
  norm_num [triple, Quartic.value, nodeLimit, widthLimit, correctedCost]
  ring

theorem triple_explicit (z : ℝ) :
    triple.value z = (12377*z^4-8284*z^3+2012*z^2-208*z+8)/64 := by
  norm_num [triple, Quartic.value]
  ring

theorem cubic_explicit (z : ℝ) :
    cubic.value z = 12377*z^3-6213*z^2+1006*z-52 := by
  norm_num [cubic, Quartic.value]
  ring

theorem triple_derivative (z : ℝ) :
    HasDerivAt triple.value (cubic.value z / 16) z := by
  convert triple.hasDerivAt z using 1
  norm_num [triple, cubic, Quartic.slope, Quartic.value]
  ring

def rootLo : ℚ := 17863610610977945354/10^20
def rootHi : ℚ := rootLo+1/10^20

private theorem cubic_left {z : ℝ} (hz : z ∈ Icc (1/6 : ℝ) (1785/10000)) :
    0 < cubic.value z := by
  simpa only [Quartic.Side.holds, Rat.cast_zero] using cubic.check_sound .above 0 (n := 6) (a := 1/6) (b := 1785/10000)
    (by decide +kernel) (by push_cast; exact hz)

private theorem cubic_right {z : ℝ} (hz : z ∈ Icc (1787/10000 : ℝ) (1/5)) :
    cubic.value z < 0 := by
  simpa only [Quartic.Side.holds, Rat.cast_zero] using cubic.check_sound .below 0 (n := 6) (a := 1787/10000) (b := 1/5)
    (by decide +kernel) (by push_cast; exact hz)

private theorem cubic_decreases : StrictAntiOn cubic.value (Icc (1785/10000 : ℝ) (1787/10000)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..)
    (fun x _ => (cubic.hasDerivAt x).continuousAt.continuousWithinAt)
  intro x hx
  rw [(cubic.hasDerivAt x).deriv]
  have hx' : x ∈ Icc (((1785/10000) : ℚ) : ℝ) (((1787/10000) : ℚ) : ℝ) := by
    push_cast
    exact interior_subset hx
  simpa only [Quartic.Side.holds, Rat.cast_zero] using
    cubic.slope.check_sound .below 0 (n := 0) (by decide +kernel) hx'

private theorem isolated_root :
    ∃ z ∈ Ioo (rootLo : ℝ) (rootHi : ℝ), cubic.value z = 0 := by
  exact intermediate_value_Ioo' (f := cubic.value) (by norm_num [rootHi, rootLo])
    (fun x _ => (cubic.hasDerivAt x).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Ioo _ _ by norm_num [cubic, Quartic.value, rootLo, rootHi])

/-- Both the isolating interval and the uniqueness interval are part of
the certificate. Positivity to the left and negativity to the right will
also prove strict maximality of the quartic. -/
theorem cubic_isolation :
    ∃ z ∈ Ioo (rootLo : ℝ) (rootHi : ℝ), cubic.value z = 0 ∧
      (∀ x ∈ Icc (1/6 : ℝ) (1/5), x < z → 0 < cubic.value x) ∧
      (∀ x ∈ Icc (1/6 : ℝ) (1/5), z < x → cubic.value x < 0) := by
  obtain ⟨z,hz,hzero⟩ := isolated_root
  have hz' : z ∈ Ioo (1785/10000 : ℝ) (1787/10000) := by
    constructor
    · exact lt_trans (by norm_num [rootLo]) hz.1
    · exact lt_trans hz.2 (by norm_num [rootLo,rootHi])
  refine ⟨z,hz,hzero,?_,?_⟩
  · intro x hx hxz
    by_cases h : x ≤ 1785/10000
    · exact cubic_left ⟨hx.1,h⟩
    · rw [← hzero]
      exact cubic_decreases ⟨le_of_not_ge h,(hxz.trans hz'.2).le⟩ (Ioo_subset_Icc_self hz') hxz
  · intro x hx hzx
    by_cases h : 1787/10000 ≤ x
    · exact cubic_right ⟨h,hx.2⟩
    · rw [← hzero]
      exact cubic_decreases (Ioo_subset_Icc_self hz') ⟨(hz'.1.trans hzx).le,le_of_not_ge h⟩ hzx

def zStar : ℝ := cubic_isolation.choose
def leadingCoefficient : ℝ := triple.value zStar

theorem zStar_spec :
    zStar ∈ Ioo (rootLo : ℝ) (rootHi : ℝ) ∧ cubic.value zStar = 0 ∧
      (∀ x ∈ Icc (1/6 : ℝ) (1/5), x < zStar → 0 < cubic.value x) ∧
      (∀ x ∈ Icc (1/6 : ℝ) (1/5), zStar < x → cubic.value x < 0) :=
  cubic_isolation.choose_spec

theorem zStar_interval : zStar ∈ Ioo (1/6 : ℝ) (1/5) :=
  ⟨lt_trans (by norm_num [rootLo]) zStar_spec.1.1,
   lt_trans zStar_spec.1.2 (by norm_num [rootHi,rootLo])⟩

theorem cubic_unique {x : ℝ} (hx : x ∈ Icc (1/6 : ℝ) (1/5)) :
    cubic.value x = 0 ↔ x = zStar := by
  constructor
  · intro he
    rcases lt_trichotomy x zStar with hl|eq|hr
    · exact False.elim ((zStar_spec.2.2.1 x hx hl).ne' he)
    · exact eq
    · exact False.elim ((zStar_spec.2.2.2 x hx hr).ne he)
  · rintro rfl
    exact zStar_spec.2.1

theorem triple_strict_max {x : ℝ} (hx : x ∈ Icc (1/6 : ℝ) (1/5)) (hne : x ≠ zStar) :
    triple.value x < leadingCoefficient := by
  have hc : Continuous triple.value := continuous_iff_continuousAt.mpr
    fun y => (triple.hasDerivAt y).continuousAt
  rcases lt_or_gt_of_ne hne with hl|hr
  · apply strictMonoOn_of_deriv_pos (convex_Icc (1/6 : ℝ) zStar) hc.continuousOn
      (fun y hy => ?_) ⟨hx.1,hl.le⟩ ⟨zStar_interval.1.le,le_rfl⟩ hl
    rw [interior_Icc] at hy
    rw [(triple_derivative _).deriv]
    exact div_pos (zStar_spec.2.2.1 _ ⟨hy.1.le,(hy.2.trans zStar_interval.2).le⟩ hy.2) (by norm_num)
  · apply strictAntiOn_of_deriv_neg (convex_Icc zStar (1/5 : ℝ)) hc.continuousOn
      (fun y hy => ?_) ⟨le_rfl,zStar_interval.2.le⟩ ⟨hr.le,hx.2⟩ hr
    rw [interior_Icc] at hy
    rw [(triple_derivative _).deriv]
    exact div_neg_of_neg_of_pos (zStar_spec.2.2.2 _ ⟨(zStar_interval.1.trans hy.1).le,hy.2.le⟩ hy.1) (by norm_num)

theorem coefficient_enclosure :
    671089673668086/10^17 < leadingCoefficient ∧ leadingCoefficient < 671089673668087/10^17 := by
  constructor
  · have e := triple.check_sound .above (671089673668086/10^17) (n := 0)
      (a := rootLo) (b := rootHi) (by decide +kernel) (Ioo_subset_Icc_self zStar_spec.1)
    norm_num [Quartic.Side.holds, leadingCoefficient] at e ⊢
    exact e
  · have e := triple.check_sound .below (671089673668087/10^17) (n := 0)
      (a := rootLo) (b := rootHi) (by decide +kernel) (Ioo_subset_Icc_self zStar_spec.1)
    norm_num [Quartic.Side.holds, leadingCoefficient] at e ⊢
    exact e

theorem rational_witness :
    nodeLimit (5/28) = 15/448 ∧ correctedCost (5/28) = 1/392 ∧
    triple.value (5/28) = 263993/39337984 ∧ 263993/39337984 < leadingCoefficient := by
  have he : triple.value (5/28) = 263993/39337984 := by norm_num [triple,Quartic.value]
  refine ⟨by norm_num [nodeLimit],by norm_num [correctedCost],he,?_⟩
  exact lt_trans (by norm_num) coefficient_enclosure.1

end Waterdrop.Allocation
