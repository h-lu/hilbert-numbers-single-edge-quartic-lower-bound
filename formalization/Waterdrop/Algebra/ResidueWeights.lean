module

public import Waterdrop.Algebra.NodeMoments
public import Waterdrop.Algebra.HermiteJet
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The active and marked weights of the reduced Hermite remainder.
A marked node belongs to both nodal factors of the divisor, which determines
the first derivative of the congruence there. -/

@[expose] public noncomputable section

namespace Waterdrop.ResidueWeights

open Polynomial Lagrange
open scoped Polynomial BigOperators

/-- Imaginary part of each spatial coefficient. -/
def imag (p : ℂ[X]) : ℝ[X] :=
  ⟨p.coeff.mapRange Complex.im rfl⟩

@[simp] theorem coeff_imag (p : ℂ[X]) (i : ℕ) : (imag p).coeff i = (p.coeff i).im := rfl

theorem degree_imag_le (p : ℂ[X]) : (imag p).degree ≤ p.degree := by
  apply (degree_le_iff_coeff_zero _ _).2
  intro i hi
  simp [coeff_eq_zero_of_degree_lt hi]

@[simp] theorem eval_imag (p : ℂ[X]) (x : ℝ) : (imag p).eval x = (p.eval (x : ℂ)).im := by
  have hd := natDegree_le_natDegree (degree_imag_le p)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), eval_eq_sum_range]
  simp [Complex.im_sum, ← Complex.ofReal_pow, Complex.mul_im]

theorem derivative_imag (p : ℂ[X]) : (imag p).derivative = imag p.derivative := by
  ext i
  simp [coeff_derivative, Complex.mul_im]

abbrev lift (p : ℝ[X]) : ℂ[X] := p.map Complex.ofRealHom

@[simp] theorem eval_lift (p : ℝ[X]) (x : ℝ) : (lift p).eval (x : ℂ) = ↑(p.eval x) :=
  eval_map_apply Complex.ofRealHom x

@[simp] theorem eval_derivative_lift (p : ℝ[X]) (x : ℝ) :
    (lift p).derivative.eval (x : ℂ) = ↑(p.derivative.eval x) := by
  rw [lift, derivative_map]
  exact eval_lift _ _

section Nodal
variable {ι K : Type*} [DecidableEq ι] [Field K]

omit [DecidableEq ι] in
theorem nodal_dvd_of_vanishing {s : Finset ι} {a : ι → K} (ha : Set.InjOn a s)
    (p : K[X]) (hz : ∀ i ∈ s, p.eval (a i) = 0) : nodal s a ∣ p := by
  apply (modByMonic_eq_zero_iff_dvd nodal_monic).1
  apply eq_zero_of_degree_lt_of_eval_index_eq_zero s ha
  · simpa using (degree_modByMonic_lt p (nodal_monic (s := s) (v := a)))
  · intro i hi
    simp [modByMonic_eq_sub_mul_div, eval_nodal_at_node hi, hz i hi]

theorem slope_ne_zero {s : Finset ι} {a : ι → K} (ha : Set.InjOn a s)
    {i : ι} (hi : i ∈ s) : (nodal s a).derivative.eval (a i) ≠ 0 := by
  rw [eval_nodal_derivative_eval_node_eq hi]
  apply eval_nodal_not_at_node
  intro j hj he
  have h := Finset.mem_erase.mp hj
  exact h.1 (ha hi h.2 he).symm

theorem reconstruct {s : Finset ι} {a w : ι → K} (ha : Set.InjOn a s)
    {p : K[X]} (hd : p.degree < s.card)
    (hp : ∀ i ∈ s, p.eval (a i) = w i * (nodal s a).derivative.eval (a i)) :
    p = NodeMoments.numerator s a w 0 := by
  apply eq_of_degrees_lt_of_eval_index_eq s ha hd (NodeMoments.numerator_degree_lt ..)
  intro i hi
  rw [hp i hi, NodeMoments.numerator, eval_finsetSum, Finset.sum_eq_single_of_mem i hi]
  · simp [eval_nodal_derivative_eval_node_eq hi]
  · intro j _ hji
    simp [eval_nodal_at_node (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)]

end Nodal

section DoubleNode

/-- Clearing the logarithmic derivative of `S F^L=R` to first order at
a double node removes the auxiliary value of `S` from the result. -/
private theorem double_log_jet (f df s ds r dr : ℂ) (L : ℕ) (hv : s*f^L = r)
    (hd : ds*f^L + s*((L : ℂ)*f^(L-1)*df) = dr) :
    ds*f^(L+1) + (L : ℂ)*r*df = dr*f := by
  rw [← hd, ← hv]
  cases L with
  | zero => simp
  | succ L =>
    simp only [Nat.add_one_sub_one, pow_succ]
    ring

/-- At a real marked value of `F`, the imaginary part of the derivative has
the weight in (3.3), including its sign and the full inverse power. -/
theorem imaginary_double_jet (f r dr : ℝ) (df s ds : ℂ) (L : ℕ) (hf : f ≠ 0)
    (hv : s*(f : ℂ)^L = (r : ℂ))
    (hd : ds*(f : ℂ)^L + s*((L : ℂ)*(f : ℂ)^(L-1)*df) = (dr : ℂ)) :
    ds.im = -(L : ℝ)*df.im*r/f^(L+1) := by
  have eqn := congrArg Complex.im (double_log_jet _ _ _ _ _ _ L hv hd)
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_mul, add_zero, zero_add] at eqn
  apply (eq_div_iff (pow_ne_zero _ hf)).2
  linarith only [eqn]

end DoubleNode

section Weights
variable {ι : Type*} [DecidableEq ι]

/-- The spatial weight in (3.3), before multiplication by the real numerator. -/
def kappa (s marked : Finset ι) (a : ι → ℝ) (F : ℂ[X]) (L : ℕ) (i : ι) : ℝ :=
  if i ∈ marked then
    -(L : ℝ) * (F.derivative.eval ↑(a i)).im /
      ((F.eval ↑(a i)).re^(L+1) *
        (nodal s a).derivative.eval (a i) * (nodal marked a).derivative.eval (a i))
  else
    ((F.eval ↑(a i))⁻¹ ^ L).im /
      ((nodal s a).derivative.eval (a i) * (nodal marked a).eval (a i))

/-- Hermite reconstruction of the imaginary numerator. The spatial modulus
is `AC`, so marked nodes carry two conditions. -/
theorem reconstruct_hermite {s marked : Finset ι} (hsub : marked ⊆ s) {a : ι → ℝ}
    (ha : Set.InjOn a s) (F S : ℂ[X]) (R : ℝ[X]) (L : ℕ)
    (hn : ∀ i ∈ s, F.eval ↑(a i) ≠ 0)
    (hr : ∀ i ∈ marked, (F.eval ↑(a i)).im = 0)
    (hcong : lift (nodal s a * nodal marked a) ∣ S*F^L - lift R)
    (hd : S.degree < (lift (nodal s a * nodal marked a)).degree) :
    imag S = nodal marked a *
      NodeMoments.numerator s a (fun i ↦ kappa s marked a F L i * R.eval (a i)) 0 := by
  obtain ⟨M, hm⟩ := hcong
  have val (i : ι) (hi : i ∈ s) : S.eval ↑(a i) * (F.eval ↑(a i))^L = ↑(R.eval (a i)) := by
    have eqn := congrArg (Polynomial.eval (↑(a i) : ℂ)) hm
    simpa [eval_nodal_at_node hi, sub_eq_zero] using eqn
  have sval (i : ι) (hi : i ∈ s) :
      S.eval ↑(a i) = (↑(R.eval (a i)) : ℂ) * (F.eval ↑(a i))⁻¹ ^ L := by
    rw [← val i hi, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hn i hi)), mul_one]
  have markedReal (i : ι) (hi : i ∈ marked) : F.eval ↑(a i) = ↑(F.eval ↑(a i)).re :=
    Complex.ext rfl (by simp [hr i hi])
  have hmark : Set.InjOn a marked := ha.mono hsub
  have hz (i : ι) (hi : i ∈ marked) : (imag S).eval (a i) = 0 := by
    rw [eval_imag, sval i (hsub hi), markedReal i hi,
      ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    exact Complex.ofReal_im _
  obtain ⟨q, hq⟩ := nodal_dvd_of_vanishing hmark (imag S) hz
  have hdeg : q.degree < (s.card : WithBot ℕ) := by
    have hqq := (degree_imag_le S).trans_lt hd
    rw [hq, lift, degree_map_eq_of_injective Complex.ofReal_injective, degree_mul,
      degree_mul, degree_nodal, degree_nodal, add_comm (s.card : WithBot ℕ)] at hqq
    exact lt_of_add_lt_add_left hqq
  rw [hq]
  congr 1
  apply reconstruct ha hdeg
  intro i hi
  have hsa := slope_ne_zero ha hi
  by_cases him : i ∈ marked
  · have hma := slope_ne_zero hmark him
    have fe := markedReal i him
    have hfReal : (F.eval ↑(a i)).re ≠ 0 := by
      intro he
      exact hn i hi (by rw [fe, he, Complex.ofReal_zero])
    have hdiff := congrArg (fun p : ℂ[X] ↦ p.derivative.eval ↑(a i)) hm
    simp only [derivative_sub, derivative_mul, derivative_pow, eval_sub, eval_add, eval_mul,
      eval_pow, eval_C, eval_derivative_lift, eval_lift, eval_nodal_at_node hi,
      eval_nodal_at_node him, zero_mul, mul_zero, add_zero, sub_eq_zero,
      Complex.ofReal_zero] at hdiff
    have himag := imaginary_double_jet (F.eval ↑(a i)).re (R.eval (a i))
      (R.derivative.eval (a i)) (F.derivative.eval ↑(a i)) (S.eval ↑(a i))
      (S.derivative.eval ↑(a i)) L hfReal (by rw [← fe]; exact val i hi)
      (by rw [← fe]; simpa [mul_assoc] using hdiff)
    have quot := congrArg (fun p : ℝ[X] ↦ p.derivative.eval (a i)) hq
    rw [derivative_imag, eval_imag, derivative_mul, eval_add, eval_mul, eval_mul,
      eval_nodal_at_node him, zero_mul, add_zero, himag] at quot
    simp only [kappa, him, ite_true]
    field_simp [hma, hsa, hfReal] at quot ⊢
    linear_combination -quot
  · have hma : (nodal marked a).eval (a i) ≠ 0 := by
      apply eval_nodal_not_at_node
      intro j hj heq
      exact him (ha hi (hsub hj) heq ▸ hj)
    have quot := congrArg (Polynomial.eval (a i)) hq
    rw [eval_imag, eval_mul, sval i hi] at quot
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero] at quot
    simp only [kappa, him, ite_false]
    field_simp [hma, hsa] at quot ⊢
    linear_combination -quot

end Weights

end Waterdrop.ResidueWeights
