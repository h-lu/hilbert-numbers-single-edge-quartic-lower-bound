module

public import QuarticHilbert.QuadraticWindows
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Local continuation of every scale root, including its local graph uniqueness. -/
@[expose] public noncomputable section
namespace QuarticHilbert.RootWindows

open scoped Topology ContDiff
open Set Filter

def firstLimit {n : ℕ} (j k : Fin n) (s : ℝ) : ℂ :=
  let l := realParameter j k s
  if k < j then ((center l + realGap l : ℝ) : ℂ) else upper l

def secondLimit {n : ℕ} (j k : Fin n) (s : ℝ) : ℂ :=
  let l := realParameter j k s
  if k < j then ((center l - realGap l : ℝ) : ℂ) else lower l

theorem indexed_simplePair {n : ℕ} (j k : Fin n) {s : ℝ} (hs : s ∈ Icc 6 9) :
    SimplePair (realParameter j k s) (firstLimit j k s) (secondLimit j k s) := by
  obtain ⟨hlo, hprev, heq, hhi⟩ := realParameter_ranges j k hs
  rcases lt_trichotomy k j with h|rfl|h
  · simp only [firstLimit, secondLimit, h, ite_true]
    have hk : k.val < j.val := h
    by_cases h2 : k.val+2 ≤ j.val
    · exact (two_positive (hlo h2).1 (hlo h2).2).2.2
    · exact (opposite_signs (hprev (by omega)).1 (hprev (by omega)).2).2.2
  · simpa only [firstLimit, secondLimit, lt_irrefl, ite_false, heq rfl] using
      (active_pair hs.1 hs.2).2.2.2.2
  · simpa only [firstLimit, secondLimit, not_lt_of_ge h.le, ite_false] using
      (higher_pair (hhi h)).2.2.2.2

theorem normalized_partial {n : ℕ} (j k : Fin n) {s : ℝ} (hs : s ∈ Icc 6 9) {a : ℂ}
    (ha : a = firstLimit j k s ∨ a = secondLimit j k s) :
    normalizedPencil 0 j k s a = 0 ∧
      ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (normalizedPencil 0 j k s) d a := by
  let l := realParameter j k s
  let m : ℂ := 4^(n-1-k.val)
  have hpair := indexed_simplePair j k hs
  have hroot := (hpair.roots_iff a).2 ha
  have hf : normalizedPencil 0 j k s = (fun u => (m*u^(2*k.val)) * limitQuadratic l u) := by
    funext u
    rw [normalizedPencil_zero, effectiveParameter_real]
    rfl
  rw [hf]
  refine ⟨by simp [l, hroot], ?_⟩
  obtain ⟨da, db, hda, hdb⟩ := hpair.derivatives
  have hp := HasDerivAt.const_mul m (hasDerivAt_pow (2*k.val) a)
  have hm : m ≠ 0 := pow_ne_zero _ (by norm_num)
  rcases ha with rfl|rfl
  · refine ⟨_, mul_ne_zero (mul_ne_zero hm (pow_ne_zero (2*k.val) hpair.left_ne)) hda, ?_⟩
    simpa only [Pi.mul_def, hroot, mul_zero, zero_add] using hp.mul da
  · refine ⟨_, mul_ne_zero (mul_ne_zero hm (pow_ne_zero (2*k.val) hpair.right_ne)) hdb, ?_⟩
    simpa only [Pi.mul_def, hroot, mul_zero, zero_add] using hp.mul db

/-- Global joint complex smoothness of the normalized polynomial in (τ,s,u). -/
theorem normalized_contDiff {n : ℕ} (j k : Fin n) :
    ContDiff ℂ ∞ (fun q : (ℂ × ℂ) × ℂ => normalizedPencil q.1.1 j k q.1.2 q.2) := by
  have hp (α β : ℂ) : ContDiff ℂ ∞
      (fun q : (ℂ × ℂ) × ℂ => normalizedProduct q.1.1 α β k q.2) := by
    apply contDiff_prod
    intro l _
    unfold normalizedFactor
    split
    · unfold scaledQuad
      fun_prop
    split <;> unfold quad <;> fun_prop
  have hw : ContDiff ℂ ∞ (fun q : (ℂ × ℂ) × ℂ => window j q.1.2) := by
    unfold window
    fun_prop
  exact (hp 10 4).sub (hw.mul (hp 1 1))

/-- Holomorphic local implicit branch for a transverse scalar complex zero.
The graph equivalence controls all nearby zeros, including real-parameter slices. -/
theorem exists_complex_root_branch {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [CompleteSpace P] {g : P × ℂ → ℂ} {p : P} {a d : ℂ}
    (hg : ContDiffAt ℂ 1 g (p,a)) (hz : g (p,a) = 0) (hd : d ≠ 0)
    (hder : HasDerivAt (fun u => g (p,u)) d a) :
    ∃ f : P → ℂ, f p = a ∧ ContDiffAt ℂ 1 f p ∧
      (∀ᶠ q in 𝓝 p, g (q,f q) = 0) ∧
      (∀ᶠ q : P × ℂ in 𝓝 (p,a), g q = 0 ↔ f q.1 = q.2) := by
  have hc : fderiv ℂ g (p,a) (0,1) = d :=
    (((hg.differentiableAt (by simp)).hasFDerivAt.comp a
      (hasFDerivAt_prodMk_right p a)).hasDerivAt.deriv).symm.trans hder.deriv
  have hinv : (fderiv ℂ g (p,a) ∘L ContinuousLinearMap.inr ℂ P ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hd), ?_⟩
    apply ContinuousLinearMap.ext
    intro u
    change u*d = fderiv ℂ g (p,a) (0,u)
    have hu : ((0:P),u) = u • ((0:P),(1:ℂ)) := by simp
    rw [hu, map_smul, hc]
    rfl
  exact ⟨hg.implicitFunction (by simp) hinv, hg.implicitFunction_apply_self (by simp) hinv,
    hg.contDiffAt_implicitFunction (by simp) hinv,
    by simpa only [hz] using hg.eventually_apply_implicitFunction (by simp) hinv,
    by simpa only [hz] using hg.eventually_apply_eq_iff_implicitFunction (by simp) hinv⟩

theorem exists_indexed_root_branch {n : ℕ} (j k : Fin n) {s : ℝ} (hs : s ∈ Icc 6 9)
    {a : ℂ} (ha : a = firstLimit j k s ∨ a = secondLimit j k s) :
    ∃ f : ℂ × ℂ → ℂ, f (0,s) = a ∧ ContDiffAt ℂ 1 f (0,s) ∧
      (∀ᶠ q : ℂ × ℂ in 𝓝 (0,(s:ℂ)), normalizedPencil q.1 j k q.2 (f q) = 0) ∧
      (∀ᶠ z : (ℂ × ℂ) × ℂ in 𝓝 ((0,(s:ℂ)),a),
        normalizedPencil z.1.1 j k z.1.2 z.2 = 0 ↔ f z.1 = z.2) := by
  obtain ⟨hz, d, hd, hder⟩ := normalized_partial j k hs ha
  exact exists_complex_root_branch ((normalized_contDiff j k).of_le (by simp)).contDiffAt hz hd hder

end QuarticHilbert.RootWindows
