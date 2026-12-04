module

public import Waterdrop.Pencil.Signs

/-! One choice of η for the entire compact union in Lemma 2.1. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Set Finset

def windowInput (n j : ℕ) (η u : ℝ) := center n j + η * height n j * u

private theorem signs_near_center {n i j : ℕ} {η t : ℝ} (hη : 0 < η)
    (ht : |t - center n j| < center n 0/16) :
    (if i+1 ∉ Allocation.marked n ∧ i ≤ j then 0 < (limitingNode n i η t).im
     else (limitingNode n i η t).im < 0) := by
  by_cases mark : i+1 ∈ Allocation.marked n
  · simpa [mark] using im_of_marked mark hη t
  · have hform := im_active_formula mark η t
    have den := denominator_pos n (i+1) hη t
    have p : 0 < 4*η*height n i := by positivity [height_pos n i]
    rcases abs_lt.mp ht with ⟨lo,hi⟩
    have hj := (center_mono n).monotone (Nat.zero_le j)
    have h₀ := center_pos n 0
    by_cases h : i ≤ j
    · simp only [mark, not_false_eq_true, h, and_self, ite_true, hform]
      exact div_pos (mul_pos p (by linarith [(center_mono n).monotone h])) den
    · simp only [mark, not_false_eq_true, h, and_false, ite_false, hform]
      have hp := (center_mono n).monotone (show j+1 ≤ i by omega)
      rw [center_step] at hp
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p (by linarith)) den

theorem common_windows (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
      (∀ j ≤ n, ∀ u : ℝ, |u| ≤ R → windowInput n j η u ∈ Ioo 0 (1/2:ℝ)) ∧
      (∀ j k, j < k → k ≤ n → ∀ u v : ℝ, |u| ≤ R → |v| ≤ R →
        windowInput n j η u < windowInput n k η v) ∧
      (∀ j ≤ n, ∀ u : ℝ, |u| ≤ R → ∀ i < n,
        if i+1 ∉ Allocation.marked n ∧ i ≤ j then
          0 < (limitingNode n i η (windowInput n j η u)).im
        else (limitingNode n i η (windowInput n j η u)).im < 0) := by
  let B := ∑ j ∈ range (n+1), height n j
  have B₀ : 0 ≤ B := Finset.sum_nonneg (fun j _ => (height_pos n j).le)
  have hB (j : ℕ) (hj : j ≤ n) : height n j ≤ B :=
    Finset.single_le_sum (f := height n) (fun i _ => (height_pos n i).le) (mem_range.mpr (by omega))
  let width := (B+1)*(R+1)
  have hw : 0 < width := mul_pos (by linarith) (by linarith)
  refine ⟨(center n 0/16)/width, div_pos (div_pos (center_pos n 0) (by norm_num)) hw,?_⟩
  intro η hη
  have ht := (lt_div_iff₀ hw).mp hη.2
  have rad (j : ℕ) (hj : j ≤ n) (u : ℝ) (hu : |u| ≤ R) :
      |windowInput n j η u - center n j| < center n 0/16 := by
    simp only [windowInput,add_sub_cancel_left,abs_mul,abs_of_pos hη.1,abs_of_pos (height_pos n j)]
    rw [mul_assoc]
    apply lt_of_le_of_lt _ ht
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul ((hB j hj).trans (by linarith)) (hu.trans (by linarith)) (abs_nonneg u)
        (by linarith : 0 ≤ B+1)) hη.1.le
  have outer : center n n = 1/4 := by
    unfold center
    rw [pow_succ]
    field_simp
  have h₀ := center_pos n 0
  have h₁ := (center_mono n).monotone (Nat.zero_le n)
  refine ⟨?_,?_,?_⟩
  · intro j hj u hu
    have hb := abs_lt.mp (rad j hj u hu)
    have low := (center_mono n).monotone (Nat.zero_le j)
    have high := (center_mono n).monotone hj
    constructor <;> linarith
  · intro j k hjk hk u v hu hv
    have left := (abs_lt.mp (rad j (hjk.le.trans hk) u hu)).2
    have right := (abs_lt.mp (rad k hk v hv)).1
    have jump := (center_mono n).monotone (Nat.succ_le_of_lt hjk)
    rw [center_step] at jump
    linarith [(center_mono n).monotone (Nat.zero_le j)]
  · intro j hj u hu i _
    exact signs_near_center hη.1 (rad j hj u hu)

end Waterdrop.Pencil
