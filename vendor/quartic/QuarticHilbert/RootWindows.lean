module

public import QuarticHilbert.PencilData
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Scale normalization in Lemma `lem:roots`. The public formulas also hold
at zero scale, where direct division of the unnormalized pencil is undefined.
The scale and window indices use zero-based `Fin n`. -/

@[expose] public noncomputable section
namespace QuarticHilbert.RootWindows

open scoped BigOperators
open Pencil

def radius {n : ℕ} (τ : ℂ) (k : Fin n) : ℂ := τ^(n-k.val)

def quad (α β v : ℂ) : ℂ := v^2 - α*v + β

def scaledQuad (α β r z : ℂ) : ℂ := z^2 - α*r*z + β*r^2

def normalizedFactor {n : ℕ} (τ α β : ℂ) (k l : Fin n) (u : ℂ) : ℂ :=
  if l < k then scaledQuad α β (τ^(k.val-l.val)) u
  else if l = k then quad α β u
  else quad α β (τ^(l.val-k.val)*u)

def scaleFactor {n : ℕ} (τ : ℂ) (k l : Fin n) : ℂ :=
  if l ≤ k then (radius τ k)^2 else (radius τ l)^2

def normalizedProduct {n : ℕ} (τ α β : ℂ) (k : Fin n) (u : ℂ) : ℂ :=
  ∏ l, normalizedFactor τ α β k l u

def normalization {n : ℕ} (τ : ℂ) (k : Fin n) : ℂ := ∏ l, scaleFactor τ k l

def window {n : ℕ} (j : Fin n) (s : ℂ) : ℂ := 4^(n-1-j.val)*s

def normalizedPencil {n : ℕ} (τ : ℂ) (j k : Fin n) (s u : ℂ) : ℂ :=
  normalizedProduct τ 10 4 k u - window j s * normalizedProduct τ 1 1 k u

theorem radius_ratio {n : ℕ} (τ : ℂ) {k l : Fin n} (h : l ≤ k) :
    radius τ l = radius τ k * τ^(k.val-l.val) := by
  unfold radius
  rw [← pow_add]
  congr 1
  have h' : l.val ≤ k.val := h
  omega

theorem factor_normalization {n : ℕ} (τ α β : ℂ) (k l : Fin n) (u : ℂ) :
    scaledQuad α β (radius τ l) (radius τ k*u) =
      scaleFactor τ k l * normalizedFactor τ α β k l u := by
  rcases lt_trichotomy l k with h|h|h
  · simp only [normalizedFactor, h, ite_true, scaleFactor, h.le]
    rw [radius_ratio τ h.le]
    unfold scaledQuad
    ring
  · subst l
    simp only [normalizedFactor, lt_irrefl, ite_false, ite_true, scaleFactor, le_refl]
    unfold scaledQuad quad
    ring
  · simp only [normalizedFactor, not_lt_of_ge h.le, ite_false, ne_of_gt h, scaleFactor,
      not_le_of_gt h]
    rw [radius_ratio τ h.le]
    unfold scaledQuad quad
    ring

theorem product_normalization {n : ℕ} (τ α β : ℂ) (k : Fin n) (u : ℂ) :
    (∏ l : Fin n, scaledQuad α β (radius τ l) (radius τ k*u)) =
      normalization τ k * normalizedProduct τ α β k u := by
  simp only [factor_normalization, Finset.prod_mul_distrib, normalization, normalizedProduct]

theorem pencil_normalization {n : ℕ} (τ : ℚ) (j k : Fin n) (t : Gaussian) (s u : ℂ)
    (ht : complexEmbedding t = window j s) :
    (pencil n τ t).eval₂ complexEmbedding (radius τ k*u) =
      normalization τ k * normalizedPencil τ j k s u := by
  rw [eval_pencil, ht]
  have he (α β : ℚ) : complexFactor n τ α β (radius τ k*u) =
      ∏ l : Fin n, scaledQuad (α:ℂ) (β:ℂ) (radius τ l) (radius τ k*u) := rfl
  rw [he, he]
  push_cast
  rw [product_normalization, product_normalization, normalizedPencil]
  ring

theorem normalization_formula {n : ℕ} (τ : ℂ) (k : Fin n) :
    normalization τ k = (radius τ k)^(2*(k.val+1)) *
      ∏ l ∈ Finset.Ioi k, (radius τ l)^2 := by
  rw [normalization]
  simp only [scaleFactor, Finset.prod_ite]
  have hle : Finset.univ.filter (· ≤ k) = Finset.Iic k := by ext; simp
  have hgt : Finset.univ.filter (fun l => ¬ l ≤ k) = Finset.Ioi k := by ext; simp
  rw [hle, hgt, Finset.prod_const, Fin.card_Iic, ← pow_mul]

theorem normalization_ne_zero {n : ℕ} {τ : ℂ} (hτ : τ ≠ 0) (k : Fin n) :
    normalization τ k ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro l _
  unfold scaleFactor radius
  split <;> exact pow_ne_zero _ (pow_ne_zero _ hτ)

theorem normalizedFactor_zero {n : ℕ} (α β : ℂ) (k l : Fin n) (u : ℂ) :
    normalizedFactor 0 α β k l u =
      (if l < k then u^2 else 1) * (if l = k then quad α β u else 1) *
      (if k < l then β else 1) := by
  rcases lt_trichotomy l k with h|h|h
  · have he : k.val-l.val ≠ 0 := Nat.sub_ne_zero_of_lt h
    simp [normalizedFactor, scaledQuad, h, h.ne, not_lt_of_ge h.le, he]
  · subst l
    simp [normalizedFactor]
  · have he : l.val-k.val ≠ 0 := Nat.sub_ne_zero_of_lt h
    simp [normalizedFactor, quad, h, h.ne', not_lt_of_ge h.le, he]

theorem normalizedProduct_zero {n : ℕ} (α β : ℂ) (k : Fin n) (u : ℂ) :
    normalizedProduct 0 α β k u = u^(2*k.val) * quad α β u * β^(n-1-k.val) := by
  unfold normalizedProduct
  simp only [normalizedFactor_zero, Finset.prod_mul_distrib]
  have hlo : Finset.univ.filter (· < k) = Finset.Iio k := by ext; simp
  have hhi : Finset.univ.filter (k < ·) = Finset.Ioi k := by ext; simp
  rw [Finset.prod_ite, Finset.prod_ite_eq', Finset.prod_ite]
  simp [hlo, hhi, Fin.card_Iio, Fin.card_Ioi, pow_mul]

def effectiveParameter {n : ℕ} (j k : Fin n) (s : ℂ) : ℂ :=
  window j s / (4:ℂ)^(n-1-k.val)

theorem normalizedPencil_zero {n : ℕ} (j k : Fin n) (s u : ℂ) :
    normalizedPencil 0 j k s u = (4:ℂ)^(n-1-k.val) * u^(2*k.val) *
      (quad 10 4 u - effectiveParameter j k s * quad 1 1 u) := by
  unfold normalizedPencil effectiveParameter
  rw [normalizedProduct_zero, normalizedProduct_zero, one_pow, mul_one]
  field_simp

/-- The effective parameter is a positive real on all the paper's windows. -/
def realParameter {n : ℕ} (j k : Fin n) (s : ℝ) : ℝ :=
  (4:ℝ)^(n-1-j.val) * s / (4:ℝ)^(n-1-k.val)

theorem effectiveParameter_real {n : ℕ} (j k : Fin n) (s : ℝ) :
    effectiveParameter j k s = (realParameter j k s : ℂ) := by
  simp [effectiveParameter, realParameter, window]

theorem realParameter_above {n : ℕ} {j k : Fin n} (h : j ≤ k) (s : ℝ) :
    realParameter j k s = (4:ℝ)^(k.val-j.val)*s := by
  have hj := j.isLt
  have hk := k.isLt
  have ho : j.val ≤ k.val := h
  have he : n-1-j.val = (k.val-j.val)+(n-1-k.val) := by omega
  unfold realParameter
  rw [he, pow_add]
  field_simp

theorem realParameter_below {n : ℕ} {j k : Fin n} (h : k ≤ j) (s : ℝ) :
    realParameter j k s = s/(4:ℝ)^(j.val-k.val) := by
  have hj := j.isLt
  have hk := k.isLt
  have ho : k.val ≤ j.val := h
  have he : n-1-k.val = (j.val-k.val)+(n-1-j.val) := by omega
  unfold realParameter
  rw [he, pow_add]
  field_simp

theorem realParameter_ranges {n : ℕ} (j k : Fin n) {s : ℝ} (hs : s ∈ Set.Icc 6 9) :
    (k.val+2 ≤ j.val → 0 < realParameter j k s ∧ realParameter j k s ≤ 9/16) ∧
    (k.val+1 = j.val → 3/2 ≤ realParameter j k s ∧ realParameter j k s ≤ 9/4) ∧
    (k = j → realParameter j k s = s) ∧
    (j < k → 24 ≤ realParameter j k s) := by
  obtain ⟨hs0, hs1⟩ := hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hkj : k ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
    rw [realParameter_below hkj]
    have hn : 2 ≤ j.val-k.val := by omega
    have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) hn
    norm_num at hp
    refine ⟨div_pos (by linarith) (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith
  · intro h
    have hkj : k ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
    rw [realParameter_below hkj, show j.val-k.val = 1 by omega, pow_one]
    constructor <;> linarith
  · rintro rfl
    simp [realParameter_above le_rfl]
  · intro h
    rw [realParameter_above h.le]
    have hn : 1 ≤ k.val-j.val := by have he : j.val < k.val := h; omega
    have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) hn
    rw [pow_one] at hp
    nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ s by linarith)]

end QuarticHilbert.RootWindows
