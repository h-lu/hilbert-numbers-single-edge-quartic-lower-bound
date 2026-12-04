module

public import Mathlib

@[expose] public section

/-! Exact rational enclosures for polynomial expressions. Certificates are
inputs to a verified evaluator, with rational comparisons reduced in Lean. -/

namespace SparseLienard.Certificate

structure Box where
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

namespace Box

def Contains (a : Box) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

def point (c : ℚ) : Box := ⟨c, c⟩
def add (a b : Box) : Box := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi, -a.lo⟩
def minBox (a b : Box) : Box := ⟨min a.lo b.lo, min a.hi b.hi⟩
def mul (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

def pow (a : Box) (n : ℕ) : Box :=
  if 0 ≤ a.lo then ⟨a.lo^n, a.hi^n⟩
  else let m := (max |a.lo| |a.hi|)^n
       ⟨-m, m⟩

theorem mem_point (c : ℚ) : (point c).Contains (c : ℝ) := ⟨le_rfl, le_rfl⟩

theorem Contains.add {a b : Box} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.add b).Contains (x+y) := by
  simpa [Box.add, Contains] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem Contains.neg {a : Box} {x : ℝ} (hx : a.Contains x) : a.neg.Contains (-x) := by
  simpa [Box.neg, Contains] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

theorem Contains.minBox {a b : Box} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.minBox b).Contains (min x y) := by
  simpa [Box.minBox, Contains] using And.intro (min_le_min hx.1 hy.1) (min_le_min hx.2 hy.2)

private theorem bound_linear {a b x k m M : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (ha : m ≤ a*k ∧ a*k ≤ M) (hb : m ≤ b*k ∧ b*k ≤ M) : m ≤ x*k ∧ x*k ≤ M := by
  rcases le_total 0 k with hk | hk
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hx.1 hk),
      (mul_le_mul_of_nonneg_right hx.2 hk).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hx.2 hk),
      (mul_le_mul_of_nonpos_right hx.1 hk).trans ha.2⟩

theorem Contains.mul {a b : Box} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.mul b).Contains (x*y) := by
  unfold Contains Box.mul
  push_cast
  apply bound_linear hx
  all_goals
    rw [mul_comm _ y]
    apply bound_linear hy
  all_goals
    first | rw [mul_comm (b.lo : ℝ) _] | rw [mul_comm (b.hi : ℝ) _]
    simp [min_le_iff, le_max_iff]

theorem Contains.pow {a : Box} {x : ℝ} (hx : a.Contains x) (n : ℕ) :
    (a.pow n).Contains (x^n) := by
  unfold Box.pow
  split_ifs with ha
  · have h₀ : 0 ≤ (a.lo : ℝ) := by exact_mod_cast ha
    simpa [Contains] using And.intro (pow_le_pow_left₀ h₀ hx.1 n)
      (pow_le_pow_left₀ (h₀.trans hx.1) hx.2 n)
  · have h : |x| ≤ max |(a.lo : ℝ)| |(a.hi : ℝ)| :=
      abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hx.1),
        hx.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    have hp := abs_le.mp (show |x^n| ≤ (max |(a.lo : ℝ)| |(a.hi : ℝ)|)^n by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) h n)
    simpa [Contains] using hp

end Box

/-- A small language sufficient for a sparse polynomial, its slope, and
minimum of competing action values. No run-time oracle occurs in its semantics. -/
inductive Expr (ι : Type) where
  | const (q : ℚ)
  | var (i : ι)
  | add (a b : Expr ι)
  | neg (a : Expr ι)
  | mul (a b : Expr ι)
  | pow (a : Expr ι) (n : ℕ)
  | minimum (a b : Expr ι)
  deriving Repr

namespace Expr

variable {ι : Type}

instance : Add (Expr ι) := ⟨add⟩
instance : Mul (Expr ι) := ⟨mul⟩
instance : Neg (Expr ι) := ⟨neg⟩
instance : Sub (Expr ι) := ⟨fun a b => add a (neg b)⟩
instance : Pow (Expr ι) ℕ := ⟨pow⟩
instance (n : ℕ) : OfNat (Expr ι) n := ⟨const n⟩

noncomputable def value (v : ι → ℝ) : Expr ι → ℝ
  | .const q => q
  | .var i => v i
  | .add a b => a.value v + b.value v
  | .neg a => -(a.value v)
  | .mul a b => a.value v * b.value v
  | .pow a n => a.value v ^ n
  | .minimum a b => min (a.value v) (b.value v)

@[simp] theorem value_mul (v : ι → ℝ) (a b : Expr ι) :
    (a*b).value v = a.value v * b.value v := rfl
@[simp] theorem value_const (v : ι → ℝ) (q : ℚ) : (const q).value v = q := rfl
@[simp] theorem value_var (v : ι → ℝ) (i : ι) : (var i).value v = v i := rfl

def enclose (B : ι → Box) : Expr ι → Box
  | .const q => .point q
  | .var i => B i
  | .add a b => (a.enclose B).add (b.enclose B)
  | .neg a => (a.enclose B).neg
  | .mul a b => (a.enclose B).mul (b.enclose B)
  | .pow a n => (a.enclose B).pow n
  | .minimum a b => (a.enclose B).minBox (b.enclose B)

theorem sound (e : Expr ι) {v : ι → ℝ} {B : ι → Box} (hv : ∀ i, (B i).Contains (v i)) :
    (e.enclose B).Contains (e.value v) := by
  induction e with
  | const q => exact Box.mem_point q
  | var i => exact hv i
  | add a b ha hb => exact ha.add hb
  | neg a ha => exact ha.neg
  | mul a b ha hb => exact ha.mul hb
  | pow a n ha => exact ha.pow n
  | minimum a b ha hb => exact ha.minBox hb

theorem positive {B : ι → Box} {v : ι → ℝ} (e : Expr ι)
    (test : 0 < (e.enclose B).lo) (hv : ∀ i, (B i).Contains (v i)) : 0 < e.value v :=
  lt_of_lt_of_le (by exact_mod_cast test) (e.sound hv).1

theorem negative {B : ι → Box} {v : ι → ℝ} (e : Expr ι)
    (test : (e.enclose B).hi < 0) (hv : ∀ i, (B i).Contains (v i)) : e.value v < 0 :=
  lt_of_le_of_lt (e.sound hv).2 (by exact_mod_cast test)

end Expr
end SparseLienard.Certificate
