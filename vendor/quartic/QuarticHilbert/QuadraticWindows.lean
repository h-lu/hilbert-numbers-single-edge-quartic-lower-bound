module

public import QuarticHilbert.RootWindows
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv

/-! The limiting quadratic and its four root configurations in Lemma
`lem:roots`. Each factorization holds for all complex arguments. -/

@[expose] public noncomputable section
namespace QuarticHilbert.RootWindows

def discriminant (l : ℝ) : ℝ := 84-3*l^2

def center (l : ℝ) : ℝ := (l-10)/(2*(l-1))

def realGap (l : ℝ) : ℝ := Real.sqrt (discriminant l)/(2*(l-1))

def imaginaryGap (l : ℝ) : ℝ := Real.sqrt (-discriminant l)/(2*(l-1))

def limitQuadratic (l z : ℂ) : ℂ := quad 10 4 z - l * quad 1 1 z

/-- An exact factorization together with distinct, nonzero roots. -/
structure SimplePair (l : ℝ) (a b : ℂ) : Prop where
  leading_ne : (1:ℂ)-(l:ℂ) ≠ 0
  factor : ∀ z, limitQuadratic l z = (1-(l:ℂ))*(z-a)*(z-b)
  distinct : a ≠ b
  left_ne : a ≠ 0
  right_ne : b ≠ 0

theorem SimplePair.roots_iff {l : ℝ} {a b : ℂ} (h : SimplePair l a b) (z : ℂ) :
    limitQuadratic l z = 0 ↔ z = a ∨ z = b := by
  simp [h.factor, h.leading_ne, sub_eq_zero]

theorem SimplePair.derivatives {l : ℝ} {a b : ℂ} (h : SimplePair l a b) :
    HasDerivAt (limitQuadratic l) ((1-l)*(a-b)) a ∧
      HasDerivAt (limitQuadratic l) ((1-l)*(b-a)) b ∧
      (1-(l:ℂ))*(a-b) ≠ 0 ∧ (1-(l:ℂ))*(b-a) ≠ 0 := by
  have hd (v z : ℂ) : HasDerivAt (fun x : ℂ => x-v) 1 z := (hasDerivAt_id z).sub_const v
  have df (z : ℂ) := (HasDerivAt.const_mul (1-(l:ℂ)) (hd a z)).mul (hd b z)
  constructor
  · simpa [funext h.factor, Pi.mul_def] using df a
  constructor
  · simpa [funext h.factor, Pi.mul_def] using df b
  exact ⟨mul_ne_zero h.leading_ne (sub_ne_zero.mpr h.distinct),
    mul_ne_zero h.leading_ne (sub_ne_zero.mpr h.distinct.symm)⟩

private theorem factor_of_vieta {l : ℝ} {a b : ℂ} (hl : l ≠ 1)
    (hsum : a+b = ((l:ℂ)-10)/((l:ℂ)-1)) (hprod : a*b = ((l:ℂ)-4)/((l:ℂ)-1))
    (hne : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) : SimplePair l a b := by
  have hlc : (l:ℂ)-1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hl
  refine ⟨by simpa only [sub_ne_zero] using (sub_ne_zero.mp hlc).symm, ?_, hne, ha, hb⟩
  intro z
  have hs := (eq_div_iff hlc).mp hsum
  have hp := (eq_div_iff hlc).mp hprod
  unfold limitQuadratic quad
  linear_combination -z * hs + hp

private theorem real_vieta {l : ℝ} (hl : l ≠ 1) (hΔ : 0 ≤ discriminant l) :
    (center l+realGap l)+(center l-realGap l) = (l-10)/(l-1) ∧
    (center l+realGap l)*(center l-realGap l) = (l-4)/(l-1) := by
  have hh := Real.sq_sqrt hΔ
  unfold center realGap
  generalize ht : Real.sqrt (discriminant l) = t at hh ⊢
  unfold discriminant at hh
  constructor <;> field_simp [sub_ne_zero.mpr hl] <;> nlinarith

private theorem real_simple {l : ℝ} (hl : l ≠ 1) (hΔ : 0 ≤ discriminant l)
    {a b : ℝ} (ha : a = center l+realGap l) (hb : b = center l-realGap l)
    (hne : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) : SimplePair l a b := by
  obtain ⟨hs, hp⟩ := real_vieta hl hΔ
  rw [← ha, ← hb] at hs hp
  apply factor_of_vieta hl <;> assumption_mod_cast

/-- At the scales at least two below the active window both roots are positive. -/
theorem two_positive {l : ℝ} (hl : 0 < l) (hu : l ≤ 9/16) :
    let a := center l+realGap l
    let b := center l-realGap l
    0 < a ∧ a < b ∧ SimplePair l (a:ℂ) (b:ℂ) := by
  dsimp only
  have h1 : l < 1 := by linarith
  have hΔ : 0 < discriminant l := by
    unfold discriminant
    nlinarith [mul_self_le_mul_self hl.le hu]
  have hc : 0 < center l := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hg : realGap l < 0 := div_neg_of_pos_of_neg (Real.sqrt_pos.mpr hΔ) (by linarith)
  have hv := (real_vieta h1.ne hΔ.le).2
  have hp : 0 < (l-4)/(l-1) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hb : 0 < center l-realGap l := sub_pos.mpr (hg.trans hc)
  have ha := (mul_pos_iff_of_pos_right hb).mp (hv ▸ hp)
  have hab : center l+realGap l < center l-realGap l := by linarith
  exact ⟨ha, hab, real_simple h1.ne hΔ.le rfl rfl hab.ne ha.ne' hb.ne'⟩

/-- At the preceding scale the plus root is positive and the minus root negative. -/
theorem opposite_signs {l : ℝ} (hl : 3/2 ≤ l) (hu : l ≤ 9/4) :
    let a := center l+realGap l
    let b := center l-realGap l
    b < 0 ∧ 0 < a ∧ SimplePair l (a:ℂ) (b:ℂ) := by
  dsimp only
  have h1 : 1 < l := by linarith
  have hΔ : 0 < discriminant l := by
    unfold discriminant
    nlinarith [mul_self_le_mul_self (show 0 ≤ l by linarith) hu]
  have hg : 0 < realGap l := div_pos (Real.sqrt_pos.mpr hΔ) (by linarith)
  have hv := (real_vieta h1.ne' hΔ.le).2
  have hp : (l-4)/(l-1) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hab : center l-realGap l < center l+realGap l := by linarith
  have hsign := mul_neg_iff.mp (hv ▸ hp)
  rcases hsign with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨hb, ha, real_simple h1.ne' hΔ.le rfl rfl hab.ne.symm ha.ne' hb.ne⟩
  · linarith

def upper (l : ℝ) : ℂ := ⟨center l, imaginaryGap l⟩

def lower (l : ℝ) : ℂ := star (upper l)

private theorem conjugate_simple {l : ℝ} (hl : 6 ≤ l) :
    0 < (upper l).im ∧ (lower l).im < 0 ∧ SimplePair l (upper l) (lower l) := by
  have h1 : 1 < l := by linarith
  have hΔ : 0 < -discriminant l := by
    unfold discriminant
    nlinarith [mul_self_le_mul_self (show (0:ℝ) ≤ 6 by norm_num) hl]
  have hg : 0 < imaginaryGap l := div_pos (Real.sqrt_pos.mpr hΔ) (by linarith)
  have hi : (lower l).im = -imaginaryGap l := rfl
  have hne : upper l ≠ lower l := fun h => by
    have := congrArg Complex.im h
    change imaginaryGap l = -imaginaryGap l at this
    linarith
  have ha : upper l ≠ 0 := fun h => hg.ne' (congrArg Complex.im h)
  have hb : lower l ≠ 0 := fun h => by
    have he := congrArg Complex.im h
    change -imaginaryGap l = 0 at he
    linarith
  refine ⟨hg, hi ▸ neg_lt_zero.mpr hg, factor_of_vieta h1.ne' ?_ ?_ hne ha hb⟩
  · have hs : center l + center l = (l-10)/(l-1) := by
      unfold center
      field_simp
      ring
    rw [show upper l + lower l = ((center l + center l : ℝ) : ℂ) by
      apply Complex.ext <;> simp [upper, lower]]
    exact_mod_cast hs
  · have hp : center l ^ 2 + imaginaryGap l ^ 2 = (l-4)/(l-1) := by
      have hh := Real.sq_sqrt hΔ.le
      unfold center imaginaryGap
      generalize ht : Real.sqrt (-discriminant l) = t at hh ⊢
      unfold discriminant at hh
      field_simp [sub_ne_zero.mpr h1.ne']
      nlinarith
    rw [show upper l * lower l = ((center l^2+imaginaryGap l^2 : ℝ) : ℂ) by
      apply Complex.ext <;> simp only [upper, lower, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_im, Complex.conj_re] <;> ring]
    exact_mod_cast hp

/-- The active pair consists of conjugates strictly to the left of the imaginary axis. -/
theorem active_pair {l : ℝ} (hl : 6 ≤ l) (hu : l ≤ 9) :
    (upper l).re < 0 ∧ (lower l).re < 0 ∧ 0 < (upper l).im ∧
      (lower l).im < 0 ∧ SimplePair l (upper l) (lower l) := by
  have hc : center l < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  exact ⟨hc, hc, conjugate_simple hl⟩

/-- Above the active scale both conjugate roots are strictly to the right. -/
theorem higher_pair {l : ℝ} (hl : 24 ≤ l) :
    0 < (upper l).re ∧ 0 < (lower l).re ∧ 0 < (upper l).im ∧
      (lower l).im < 0 ∧ SimplePair l (upper l) (lower l) := by
  have hc : 0 < center l := div_pos (by linarith) (by linarith)
  exact ⟨hc, hc, conjugate_simple (by linarith)⟩

end QuarticHilbert.RootWindows
