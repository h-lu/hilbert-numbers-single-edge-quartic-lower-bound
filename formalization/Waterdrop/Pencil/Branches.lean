module

public import QuarticHilbert.RootContinuation
public import Waterdrop.Algebra.HermiteJet

/-! The normalized equation (A.1) with complex time and scale. A finite
node i here is numbered from zero, so its two input centers are Z i and
Z (i+1), and its spatial scale is τ^(n-i). -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Complex Polynomial Lagrange Filter Finset
open scoped Topology ContDiff Polynomial

def rootLimit (c before after t : ℂ) := c * (t-before)/(t-after)

def jump (Z : ℕ → ℂ) (i : ℕ) := Z (i+1)-Z i

def localTerm (Z c : ℕ → ℂ) (h i : ℕ) (τ v : ℂ) : ℂ :=
  if i < h then jump Z i * (c i*τ^(h-i))/(v-c i*τ^(h-i))
  else if h < i then jump Z i * (τ^(i-h)*v)/(τ^(i-h)*v-c i)
  else 0

def tailValue (s : ℕ) (γ w : ℂ) := γ⁻¹*w*(1-I*w)^(s-1)

def normalized (n s h : ℕ) (Z c : ℕ → ℂ) (γ τ t v : ℂ) : ℂ :=
  (Z (h+1)-t)*v-c h*(Z h-t) + (v-c h)*
    ((∑ i ∈ range n, localTerm Z c h i τ v) + tailValue s γ (τ^(n-h)*v))

theorem normalized_zero {n h : ℕ} (s : ℕ) (hh : h < n) (Z c : ℕ → ℂ) (γ t v : ℂ) :
    normalized n s h Z c γ 0 t v = (Z (h+1)-t)*v - c h*(Z h-t) := by
  have hterm (i : ℕ) : localTerm Z c h i 0 v = 0 := by
    unfold localTerm
    split_ifs with hi hi'
    · simp [zero_pow (by omega : h-i ≠ 0)]
    · simp [zero_pow (by omega : i-h ≠ 0)]
    · rfl
  simp [normalized, hterm, zero_pow (by omega : n-h ≠ 0), tailValue]

private theorem smooth_localTerm {n h i : ℕ} {Z c : ℕ → ℂ} {v t : ℂ}
    (hv : v ≠ 0) (hi : i < n) (hc : ∀ j < n, c j ≠ 0)
    {N : WithTop ℕ∞} :
    ContDiffAt ℂ N (fun q : (ℂ × ℂ) × ℂ => localTerm Z c h i q.1.1 q.2) ((0,t),v) := by
  unfold localTerm
  split_ifs with hl hr
  · fun_prop (disch := simp [zero_pow (by omega : h-i ≠ 0),hv])
  · fun_prop (disch := simp [zero_pow (by omega : i-h ≠ 0),hc i hi])
  · fun_prop

/-- All spatial partials of (A.1) are regular at a nonzero limiting value. -/
theorem normalized_smooth {n s h : ℕ} {Z c : ℕ → ℂ} {γ t v : ℂ}
    (hv : v ≠ 0) (hc : ∀ j < n, c j ≠ 0) {N : WithTop ℕ∞} :
    ContDiffAt ℂ N (fun q : (ℂ × ℂ) × ℂ => normalized n s h Z c γ q.1.1 q.1.2 q.2)
      ((0,t),v) := by
  have sm : ContDiffAt ℂ N (fun q : (ℂ × ℂ) × ℂ =>
      ∑ i ∈ range n, localTerm Z c h i q.1.1 q.2) ((0,t),v) :=
    ContDiffAt.sum (fun i hi => smooth_localTerm hv (mem_range.mp hi) hc)
  dsimp only [normalized,tailValue]
  fun_prop

/-- A local branch with a locally unique graph, for the manuscript's
rational equation at an individual limiting node and input. -/
theorem exists_normalized_branch {n s h : ℕ} (hh : h < n)
    (Z c : ℕ → ℂ) (γ t : ℂ) (hc : ∀ j < n, c j ≠ 0)
    (htBefore : t ≠ Z h) (htAfter : t ≠ Z (h+1)) :
    let a := rootLimit (c h) (Z h) (Z (h+1)) t
    ∃ f : ℂ × ℂ → ℂ, f (0,t) = a ∧ ContDiffAt ℂ 1 f (0,t) ∧
      (∀ᶠ q : ℂ × ℂ in 𝓝 (0,t), normalized n s h Z c γ q.1 q.2 (f q) = 0) ∧
      (∀ᶠ q : (ℂ × ℂ) × ℂ in 𝓝 ((0,t),a), normalized n s h Z c γ q.1.1 q.1.2 q.2 = 0 ↔
        f q.1 = q.2) := by
  let a := rootLimit (c h) (Z h) (Z (h+1)) t
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero (hc h hh) (sub_ne_zero.mpr htBefore)) (sub_ne_zero.mpr htAfter)
  apply QuarticHilbert.RootWindows.exists_complex_root_branch
    (g := fun q : (ℂ × ℂ) × ℂ => normalized n s h Z c γ q.1.1 q.1.2 q.2)
    (d := Z (h+1)-t)
  · exact normalized_smooth ha hc
  · rw [normalized_zero s hh]
    unfold rootLimit
    field_simp [sub_ne_zero.mpr htAfter]
    ring
  · exact sub_ne_zero.mpr htAfter.symm
  · simp only [normalized_zero s hh]
    simpa using ((hasDerivAt_id a).const_mul (Z (h+1)-t)).sub_const (c h*(Z h-t))

/-- Clearing the pencil at a regular argument recovers the original
rational function. The identity applies to arbitrary spatial tails. -/
theorem cleared_at_regular {a Z : ℕ → ℂ} (n : ℕ) (tail : ℂ[X]) (w : ℂ)
    (hw : ∀ i < n, w ≠ a i) :
    (HermiteJet.cleared (range n) a (jump Z) (Z 0) tail).eval w =
      (nodal (range n) a).eval w *
        (Z 0 + tail.eval w + ∑ i ∈ range n, jump Z i*w/(w-a i)) := by
  rw [HermiteJet.cleared, eval_add, eval_finsetSum, eval_mul, eval_add, eval_C,
    mul_add _ (_ + _)]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [eval_mul, eval_mul, eval_C, eval_X]
  have fac : nodal (range n) a = (X-C (a i))*nodal ((range n).erase i) a := by
    unfold nodal
    exact (mul_prod_erase (range n) (fun j => X-C (a j)) hi).symm
  rw [fac, eval_mul, eval_sub, eval_X, eval_C]
  field_simp [sub_ne_zero.mpr (hw i (mem_range.mp hi))]

end Waterdrop.Pencil
