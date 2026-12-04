module

public import Waterdrop.Algebra.NodeMoments
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Centered polynomial tests for signed real-node moments and the finite
linear problem determining a monic numerator and its common correction. -/

@[expose] public noncomputable section

namespace Waterdrop.CenteredMoments

open Polynomial Lagrange NodeMoments
open scoped Polynomial BigOperators

variable {ι K : Type*} [Field K]

def mean (s : Finset ι) (v : ι → K) : K := (∑ i ∈ s, v i) / s.card

def test (s : Finset ι) (a v : ι → K) (q : K[X]) : K :=
  ∑ i ∈ s, v i * q.eval (a i)

theorem test_coeff (s : Finset ι) (a v : ι → K) (q : K[X]) :
    test s a v q = ∑ h ∈ Finset.range (q.natDegree+1), q.coeff h * moment s a v h := by
  unfold test moment
  simp_rw [eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Initial moments are precisely the dual equations on all bounded-degree
polynomials, including the zero polynomial. -/
theorem moments_iff_tests (s : Finset ι) (a v : ι → K) (k : ℕ) :
    (∀ h ≤ k, moment s a v h = 0) ↔
      ∀ q : K[X], q.natDegree ≤ k → test s a v q = 0 := by
  constructor
  · intro h q hq
    rw [test_coeff]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [h i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hq), mul_zero]
  · intro h i hi
    simpa [test, moment] using h (X^i) (by simpa using hi)

private theorem test_subtract (s : Finset ι) (a v : ι → K) (c : K) (q : K[X]) :
    test s a (fun i ↦ v i-c) q = test s a v q - c*(∑ i ∈ s, q.eval (a i)) := by
  simp [test, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

variable [CharZero K]

/-- The zeroth equation determines the logarithmic correction. The remaining
test space has codimension one and consists of polynomials with zero nodal mean. -/
theorem moments_iff_centered (s : Finset ι) (hs : s.Nonempty) (a v : ι → K)
    (c : K) (k : ℕ) :
    (∀ h ≤ k, moment s a (fun i ↦ v i-c) h = 0) ↔
      c = mean s v ∧
        ∀ q : K[X], q.natDegree ≤ k → (∑ i ∈ s, q.eval (a i)) = 0 → test s a v q = 0 := by
  rw [moments_iff_tests]
  have hc : (s.card : K) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  constructor
  · intro h
    have htot := h 1 (by simp)
    simp [test, Finset.sum_sub_distrib] at htot
    refine ⟨(eq_div_iff hc).2 (by linear_combination -htot), ?_⟩
    intro q hq hz
    simpa [test_subtract, hz] using h q hq
  · rintro ⟨rfl, h⟩ q hq
    let d := mean s (fun i ↦ q.eval (a i))
    have hzero : ∑ i ∈ s, (q-C d).eval (a i) = 0 := by
      simp [d, mean, Finset.sum_sub_distrib]
      field_simp
      ring
    have hh := h (q-C d) ((natDegree_sub_le ..).trans (max_le hq (by simp))) hzero
    simp [test, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hh
    rw [test_subtract]
    unfold test mean
    dsimp [d, mean] at hh
    linear_combination hh

/-- The centered monomial tests as one linear operator on polynomials. -/
def operator (s : Finset ι) (a w : ι → K) (k : ℕ) : K[X] →ₗ[K] (Fin k → K) where
  toFun p j := ∑ i ∈ s, w i*p.eval (a i)*
    (a i^(j.val+1)-mean s (fun i ↦ a i^(j.val+1)))
  map_add' p q := by
    funext j
    simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    funext j
    simp [Finset.mul_sum, smul_eq_mul, mul_left_comm, mul_assoc]

/-- Kernel condition on polynomials of degree strictly below the number
of tests. A later estimate verifies it uniformly for separated inputs. -/
def Nondegenerate (s : Finset ι) (a w : ι → K) (k : ℕ) : Prop :=
  ∀ p : K[X], p.degree < k → operator s a w k p = 0 → p = 0

theorem moments_iff_operator (s : Finset ι) (hs : s.Nonempty) (a w : ι → K)
    (p : K[X]) (c : K) (k : ℕ) :
    (∀ h ≤ k, moment s a (fun i ↦ w i * p.eval (a i)-c) h = 0) ↔
      c = mean s (fun i ↦ w i * p.eval (a i)) ∧ operator s a w k p = 0 := by
  have hc : (s.card : K) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have calcMean (h : ℕ) :
      moment s a (fun i ↦ w i*p.eval (a i)-mean s (fun j ↦ w j*p.eval (a j))) h =
      ∑ i ∈ s, w i*p.eval (a i)*(a i^h-mean s (fun j ↦ a j^h)) := by
    simp [moment, mean, mul_sub, sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  constructor
  · intro h
    have hm := ((moments_iff_centered s hs a _ c k).1 h).1
    refine ⟨hm, ?_⟩
    funext j
    simpa only [hm, calcMean, operator, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      using h (j.val+1) j.isLt
  · rintro ⟨rfl, hh⟩ h hle
    cases h with
    | zero =>
      simp [moment, mean, Finset.sum_sub_distrib]
      field_simp
      ring
    | succ n =>
      rw [calcMean]
      exact congrFun hh ⟨n, hle⟩

/-- For fixed nodes, nonsingularity of the degree-`< k` system gives a
unique monic degree-`k` polynomial, together with its unique common correction. -/
theorem existsUnique_of_nondegenerate (s : Finset ι) (hs : s.Nonempty) (a w : ι → K)
    (k : ℕ) (hker : Nondegenerate s a w k) :
    ∃! u : K[X] × K, u.1.Monic ∧ u.1.natDegree = k ∧
      ∀ h ≤ k, moment s a (fun i ↦ w i*u.1.eval (a i)-u.2) h = 0 := by
  let T := operator s a w k
  let E := degreeLTEquiv K k
  let lower : (Fin k → K) →ₗ[K] K[X] := (degreeLT K k).subtype.comp E.symm.toLinearMap
  let M := T.comp lower
  have hM : Function.Injective M := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have he := hker (lower x) (mem_degreeLT.mp (E.symm x).property) hx
    apply E.symm.injective
    exact Subtype.ext (by simpa [lower] using he)
  have hsur : Function.Surjective M := (LinearMap.injective_iff_surjective).1 hM
  obtain ⟨x, hx⟩ := hsur (-(T (X^k)))
  let p := X^k + lower x
  have hlow : (lower x).degree < k := mem_degreeLT.mp (E.symm x).property
  have hp : p.Monic := monic_X_pow_add hlow
  have hdeg : p.natDegree = k := by
    rw [← natDegree_X_pow (R := K) k, natDegree_eq_of_degree_eq
      (degree_add_eq_left_of_degree_lt (show (lower x).degree < (X^k).degree by simpa using hlow))]
  have htp : T p = 0 := by
    change T (X^k + lower x) = _
    rw [map_add, show T (lower x) = _ from hx, add_neg_cancel]
  refine ⟨⟨p, mean s (fun i ↦ w i*p.eval (a i))⟩,
    ⟨hp, hdeg, (moments_iff_operator s hs a w p _ k).2 ⟨rfl, htp⟩⟩, ?_⟩
  rintro ⟨p',c'⟩ ⟨hm', hd', hsol⟩
  obtain ⟨hc', ht'⟩ := (moments_iff_operator s hs a w p' c' k).1 hsol
  have hd : (p'-p).degree < k := by
    have h₁ : p'.degree = (k : WithBot ℕ) := by rw [degree_eq_natDegree hm'.ne_zero, hd']
    have h₂ : p.degree = (k : WithBot ℕ) := by rw [degree_eq_natDegree hp.ne_zero, hdeg]
    have ht := degree_sub_lt_left (h₁.trans h₂.symm) hm'.ne_zero (hm'.trans hp.symm)
    exact ht.trans_eq h₁
  have he := hker _ hd (by change T (p'-p) = _; rw [map_sub, htp, ht', sub_zero])
  obtain rfl := sub_eq_zero.mp he
  exact Prod.ext rfl hc'

/-- Using one more outer node in the same injectivity test proves that the
first omitted moment of the monic solution cannot also vanish. -/
theorem next_moment_ne_zero (s : Finset ι) (hs : s.Nonempty) (a w : ι → K)
    {p : K[X]} {c : K} {k : ℕ} (hp : p.Monic) (hd : p.natDegree = k)
    (hsol : ∀ h ≤ k, moment s a (fun i ↦ w i*p.eval (a i)-c) h = 0)
    (hker : Nondegenerate s a w (k+1)) :
    moment s a (fun i ↦ w i*p.eval (a i)-c) (k+1) ≠ 0 := by
  intro hzero
  have hz (j : ℕ) (hj : j ≤ k+1) : moment s a (fun i ↦ w i*p.eval (a i)-c) j = 0 := by
    rcases Nat.lt_or_eq_of_le hj with he | rfl
    · exact hsol j (Nat.le_of_lt_succ he)
    · exact hzero
  have hh := ((moments_iff_operator s hs a w p c (k+1)).1 hz).2
  apply hp.ne_zero
  apply hker p _ hh
  rw [degree_eq_natDegree hp.ne_zero, hd]
  exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k)

end Waterdrop.CenteredMoments
