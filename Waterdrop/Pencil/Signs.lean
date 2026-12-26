module

public import Waterdrop.Pencil.Branches
public import Waterdrop.Allocation.Integer

/-! Signs of the Möbius limit of the scaled node, including the last window
and zero input. Centers are written as 4^j/4^(n+1). -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Set Filter Complex
open scoped Topology

def center (n j : ℕ) : ℝ := (4:ℝ)^j / 4^(n+1)
def nodeSign (n i : ℕ) : ℝ := if i ∈ Allocation.marked n then -4 else 4

def height (n : ℕ) : ℕ → ℝ
  | 0 => (8^(n-(Allocation.marked n).length) : ℝ)⁻¹
  | j+1 => if j+1 ∈ Allocation.marked n then height n j else 8*height n j

def platform (n : ℕ) (η : ℝ) (j : ℕ) : ℂ := ⟨center n j,η*height n j⟩

theorem height_pos (n j : ℕ) : 0 < height n j := by
  induction j with
  | zero => dsimp [height]; positivity
  | succ j ih => dsimp [height]; split <;> positivity

theorem center_pos (n j : ℕ) : 0 < center n j := by unfold center; positivity

theorem center_step (n j : ℕ) : center n (j+1) = 4*center n j := by
  unfold center
  rw [pow_succ]
  ring

theorem center_mono (n : ℕ) : StrictMono (center n) :=
  strictMono_nat_of_lt_succ (fun j => by rw [center_step]; linarith [center_pos n j])

def limitingNode (n i : ℕ) (η t : ℝ) : ℂ :=
  rootLimit (nodeSign n (i+1) : ℝ) (platform n η i) (platform n η (i+1)) t

theorem limitingNode_im (n i : ℕ) (η t : ℝ) :
    (limitingNode n i η t).im =
    nodeSign n (i+1) * η *
      ((height n (i+1)-height n i)*t + height n i*center n (i+1)-height n (i+1)*center n i) /
      normSq ((t:ℂ)-platform n η (i+1)) := by
  simp [limitingNode,rootLimit,platform,Complex.div_im,Complex.mul_re,Complex.mul_im]
  ring

theorem denominator_pos (n i : ℕ) {η : ℝ} (hη : 0 < η) (t : ℝ) :
    0 < normSq ((t:ℂ)-platform n η i) := by
  apply Complex.normSq_pos.mpr
  apply sub_ne_zero.mpr
  intro h
  have := congrArg Complex.im h
  change 0 = η*height n i at this
  exact (mul_pos hη (height_pos _ _)).ne' this.symm

theorem im_of_marked {n i : ℕ} (mark : i+1 ∈ Allocation.marked n) {η : ℝ}
    (hη : 0 < η) (t : ℝ) : (limitingNode n i η t).im < 0 := by
  rw [limitingNode_im, nodeSign, ite_eq_left mark, height, ite_eq_left mark, center_step]
  apply div_neg_of_neg_of_pos _ (denominator_pos _ _ hη t)
  have b := height_pos n i
  have l := center_pos n i
  have pos : 0 < height n i * center n i := mul_pos b l
  have hneg : -4*η < 0 := by linarith
  apply mul_neg_of_neg_of_pos hneg
  nlinarith

theorem im_active_formula {n i : ℕ} (active : i+1 ∉ Allocation.marked n) (η t : ℝ) :
    (limitingNode n i η t).im =
      (4*η*height n i)*(7*t-4*center n i) / normSq ((t:ℂ)-platform n η (i+1)) := by
  rw [limitingNode_im, nodeSign, ite_eq_right active, height, ite_eq_right active, center_step]
  ring

theorem center_cut (n i j : ℕ) :
    (i ≤ j → 0 < 7*center n j-4*center n i) ∧
    (j < i → 7*center n j-4*center n i < 0) := by
  constructor
  · intro hij
    linarith [(center_mono n).monotone hij,center_pos n i]
  · intro hji
    have h := (center_mono n).monotone (Nat.succ_le_of_lt hji)
    rw [center_step] at h
    linarith [center_pos n j]

/-- At center j the upper limiting nodes have precisely the manuscript's
active labels 1..j+1 (label i+1 in this file). Every other one is strictly
below the real axis. -/
theorem center_sign (n i j : ℕ) {η : ℝ} (hη : 0 < η) :
    (if i+1 ∉ Allocation.marked n ∧ i ≤ j then
      0 < (limitingNode n i η (center n j)).im else
      (limitingNode n i η (center n j)).im < 0) := by
  by_cases mark : i+1 ∈ Allocation.marked n
  · simpa [mark] using im_of_marked mark hη (center n j)
  · rw [im_active_formula mark]
    have den := denominator_pos n (i+1) hη (center n j)
    have pref : 0 < 4*η*height n i := by positivity [height_pos n i]
    by_cases ord : i ≤ j
    · simpa [mark,ord] using div_pos (mul_pos pref ((center_cut n i j).1 ord)) den
    · simpa [mark,ord] using div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg pref ((center_cut n i j).2 (lt_of_not_ge ord))) den

theorem zero_input_below (n i : ℕ) {η : ℝ} (hη : 0 < η) :
    (limitingNode n i η 0).im < 0 := by
  by_cases mark : i+1 ∈ Allocation.marked n
  · exact im_of_marked mark hη 0
  · rw [im_active_formula mark]
    apply div_neg_of_neg_of_pos _ (denominator_pos _ _ hη _)
    have pref : 0 < 4*η*height n i := by positivity [height_pos n i]
    exact mul_neg_of_pos_of_neg pref (by linarith [center_pos n i])

/-- The same teardrop contains each upper root for which the angular bound
and the small height of Appendix A.1 have been established. -/
theorem sector_inside {X Y K : ℝ} (hK : 0 < K) (hY : 0 < Y) (ht : Y < 1/16)
    (hX : |X| < 2*K*Y) : Y ∈ Ioo 0 (1/4:ℝ) ∧ X^2 < 16*K^2*Y^2*(1-4*Y) := by
  refine ⟨⟨hY,by linarith⟩,?_⟩
  have hs := mul_self_lt_mul_self (abs_nonneg X) hX
  rw [abs_mul_abs_self] at hs
  have hpos : 0 < (2*K*Y)^2 := sq_pos_of_pos (by positivity)
  nlinarith [mul_pos hpos (show 0 < 1-16*Y by linarith)]

end Waterdrop.Pencil
