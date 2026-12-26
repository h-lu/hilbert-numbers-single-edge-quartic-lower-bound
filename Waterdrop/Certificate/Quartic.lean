module

public import SparseLienard.Interval

/-! Shift the origin to each rational midpoint before interval evaluation.
Near a stationary point this keeps the linear coefficient small. The
acceptance theorem covers all real arguments, including subdivision points. -/

@[expose] public section
namespace Waterdrop.Certificate
open SparseLienard.Certificate

structure Quartic where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ
  deriving DecidableEq

namespace Quartic

def value (p : Quartic) (x : ℝ) : ℝ :=
  p.c0 + x * (p.c1 + x * (p.c2 + x * (p.c3 + x * p.c4)))

def slope (p : Quartic) : Quartic := ⟨p.c1, 2*p.c2, 3*p.c3, 4*p.c4, 0⟩

theorem hasDerivAt (p : Quartic) (x : ℝ) : HasDerivAt p.value (p.slope.value x) x := by
  have dy := hasDerivAt_id x
  have d3 := (dy.mul_const (p.c4 : ℝ)).const_add (p.c3 : ℝ)
  have d2 := (dy.mul d3).const_add (p.c2 : ℝ)
  have d1 := (dy.mul d2).const_add (p.c1 : ℝ)
  convert (dy.mul d1).const_add (p.c0 : ℝ) using 1
  · rfl
  · simp [slope, value]
    ring

def centered (p : Quartic) (c : ℚ) : Quartic :=
  ⟨p.c0+c*(p.c1+c*(p.c2+c*(p.c3+c*p.c4))),
   p.c1+c*(2*p.c2+c*(3*p.c3+4*c*p.c4)),
   p.c2+c*(3*p.c3+6*c*p.c4), p.c3+4*c*p.c4, p.c4⟩

theorem centered_value (p : Quartic) (c : ℚ) (x : ℝ) :
    (p.centered c).value (x-c) = p.value x := by
  simp [centered, value]
  ring

def expression (p : Quartic) : Expr Unit :=
  let x : Expr Unit := .var ()
  .const p.c0 + x * (.const p.c1 + x * (.const p.c2 + x * (.const p.c3 + x * .const p.c4)))

theorem expression_value (p : Quartic) (x : ℝ) :
    p.expression.value (fun _ => x) = p.value x := rfl

def bounds (p : Quartic) (a b : ℚ) : Box :=
  let c := (a+b)/2
  ((p.centered c).expression).enclose (fun _ => ⟨a-c,b-c⟩)

theorem bounds_sound (p : Quartic) {a b : ℚ} {x : ℝ}
    (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ)) : (p.bounds a b).Contains (p.value x) := by
  let c := (a+b)/2
  have hvar : ∀ i : Unit, (⟨a-c,b-c⟩ : Box).Contains (x-(c:ℝ)) := by
    intro _
    simpa [Box.Contains] using And.intro (sub_le_sub_right hx.1 (c:ℝ)) (sub_le_sub_right hx.2 (c:ℝ))
  have h := ((p.centered c).expression).sound (v := fun _ => x-c) hvar
  rwa [expression_value, centered_value] at h

inductive Side | above | below

def Side.test (s : Side) (b : Box) (y : ℚ) : Bool :=
  match s with | .above => decide (y < b.lo) | .below => decide (b.hi < y)

def Side.holds (s : Side) (x y : ℝ) : Prop :=
  match s with | .above => y < x | .below => x < y

theorem Side.sound {s : Side} {b : Box} {y : ℚ} {x : ℝ}
    (h : s.test b y = true) (hx : b.Contains x) : s.holds x y := by
  cases s with
  | above =>
    have e : y < b.lo := of_decide_eq_true h
    exact lt_of_lt_of_le (by exact_mod_cast e) hx.1
  | below =>
    have e : b.hi < y := of_decide_eq_true h
    exact lt_of_le_of_lt hx.2 (by exact_mod_cast e)

def check (p : Quartic) (s : Side) (y : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0, a, b => s.test (p.bounds a b) y
  | n+1, a, b => s.test (p.bounds a b) y ||
      (p.check s y n a ((a+b)/2) && p.check s y n ((a+b)/2) b)

theorem check_sound (p : Quartic) (s : Side) (y : ℚ) {n : ℕ} {a b : ℚ}
    (h : p.check s y n a b = true) {x : ℝ} (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ)) :
    s.holds (p.value x) y := by
  induction n generalizing a b with
  | zero => exact Side.sound h (p.bounds_sound hx)
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp h with ok | halves
    · exact Side.sound ok (p.bounds_sound hx)
    · obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp halves
      rcases le_total x (((a+b)/2 : ℚ) : ℝ) with hx'|hx'
      · exact ih left ⟨hx.1,hx'⟩
      · exact ih right ⟨hx',hx.2⟩

end Quartic
end Waterdrop.Certificate
