module

public import Waterdrop.Algebra.ResidueWeights

/-! Factorization of the last two actual Hermite coefficients from Section 3. -/

@[expose] public noncomputable section

namespace Waterdrop.ReducedBlocks

open Polynomial Lagrange HermiteJet ResidueWeights
open scoped Polynomial

variable {K : Type*} [Field K]

theorem remainder_common_factor {E D : K[X]} (hE : E.Monic) (hD : D.Monic) (P : K[X]) :
    (E * P) %ₘ (E * D) = E * (P %ₘ D) := by
  apply (div_modByMonic_unique (P /ₘ D) _ (hE.mul hD) ?_).2
  constructor
  · rw [mul_assoc, ← mul_add, modByMonic_add_div]
  · rw [degree_mul, degree_mul]
    exact WithBot.add_lt_add_left (degree_ne_bot.mpr hE.ne_zero) (degree_modByMonic_lt _ hD)

/-- Cancelling the maximal common power of `A` leaves a remainder modulo
`D`. It applies both to `D=C` and to the preceding block with `D=AC`. -/
theorem factor_block {A D : K[X]} (hA : A.Monic) (hD : D.Monic) (G R : K[X]) (j : ℕ) :
    block (A^j * D) A G R j = A^j * ((R*G^(j+1)) %ₘ D) := by
  unfold block
  rw [show R*A^j*G^(j+1) = A^j*(R*G^(j+1)) by ring,
    remainder_common_factor (hA.pow j) hD]

theorem inverse_dvd_iff {D F G : K[X]} :
    D ∣ F*G - 1 ↔ AdjoinRoot.mk D F * AdjoinRoot.mk D G = 1 := by
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, map_one, sub_eq_zero]

theorem reduced_congruence {D F G : K[X]} (h : D ∣ F*G-1) (R : K[X]) (l : ℕ) :
    D ∣ ((R*G^l) %ₘ D) * F^l - R := by
  apply AdjoinRoot.mk_eq_mk.mp
  have hv := inverse_dvd_iff.mp h
  simp only [modByMonic_eq_sub_mul_div, map_mul, map_sub, AdjoinRoot.mk_self, zero_mul,
    sub_zero, map_pow]
  rw [mul_assoc, ← mul_pow, mul_comm (AdjoinRoot.mk D G), hv, one_pow, mul_one]

theorem imag_mul_lift (A : ℝ[X]) (S : ℂ[X]) : imag (lift A * S) = A * imag S := by
  apply Polynomial.funext
  intro x
  simp [Complex.mul_im]

theorem imag_zero_of_real_nodes {ι : Type*} {s : Finset ι} {a : ι → ℝ}
    (ha : Set.InjOn a s) (F G : ℂ[X]) (R : ℝ[X]) (l : ℕ)
    (hi : lift (nodal s a) ∣ F*G-1)
    (hr : ∀ i ∈ s, (F.eval ↑(a i)).im = 0) :
    imag ((lift R*G^l) %ₘ lift (nodal s a)) = 0 := by
  let D := lift (nodal s a)
  let S := (lift R * G^l) %ₘ D
  change imag S = 0
  apply eq_zero_of_degree_lt_of_eval_index_eq_zero s ha
  · have h : S.degree < D.degree := degree_modByMonic_lt _ (nodal_monic.map _)
    exact (degree_imag_le S).trans_lt (by simpa [D, lift] using h)
  · intro i hm
    have fk : F.eval ↑(a i) * G.eval ↑(a i) = 1 := by
      obtain ⟨M, eqn⟩ := hi
      have e := congrArg (Polynomial.eval (↑(a i) : ℂ)) eqn
      simpa [eval_nodal_at_node hm, sub_eq_zero] using e
    have hf : F.eval ↑(a i) ≠ 0 := left_ne_zero_of_mul_eq_one fk
    have hd : S.eval ↑(a i) * (F.eval ↑(a i))^l = ↑(R.eval (a i)) := by
      obtain ⟨M, eqn⟩ := reduced_congruence hi (lift R) l
      have e := congrArg (Polynomial.eval (↑(a i) : ℂ)) eqn
      simpa [S, D, eval_nodal_at_node hm, sub_eq_zero] using e
    have he : S.eval ↑(a i) = (↑(R.eval (a i)) : ℂ) * (F.eval ↑(a i))⁻¹^l := by
      rw [← hd, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hf), mul_one]
    have hreal : F.eval ↑(a i) = ↑(F.eval ↑(a i)).re := Complex.ext rfl (by simp [hr i hm])
    rw [eval_imag, he, hreal, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    exact Complex.ofReal_im _

section
variable {ι : Type*} [DecidableEq ι] {s marked : Finset ι} {a : ι → ℝ}

private theorem lift_divisor (A D : ℝ[X]) (j : ℕ) :
    lift (A^j * D) = (lift A)^j * lift D := by
  simp [lift]

omit [DecidableEq ι] in
/-- The coefficient `C_L` has real coefficients, including the empty
marked-node case. -/
theorem highest_real (hsub : marked ⊆ s) (ha : Set.InjOn a s)
    (F G : ℂ[X]) (R : ℝ[X]) (L : ℕ)
    (hi : lift ((nodal s a)^L * nodal marked a) ∣ F*G-1)
    (hr : ∀ i ∈ marked, (F.eval ↑(a i)).im = 0) :
    imag (block (lift ((nodal s a)^L * nodal marked a)) (lift (nodal s a)) G (lift R) L) = 0 := by
  let A := nodal s a
  let D := nodal marked a
  have hinv : lift D ∣ F*G-1 :=
    (show lift D ∣ lift (A^L * D) by rw [lift_divisor]; exact dvd_mul_left _ _).trans hi
  rw [lift_divisor, factor_block (nodal_monic.map _) (nodal_monic.map _),
    ← Polynomial.map_pow, imag_mul_lift,
    imag_zero_of_real_nodes (ha.mono hsub) F G R _ hinv hr, mul_zero]

/-- The actual penultimate Hermite coefficient multiplied by `A²` is
divisible by the full fixed divisor. Its explicit quotient is the spatial
partial-fraction numerator of Proposition 3.1, prior to the common shift. -/
theorem penultimate_weighted (hsub : marked ⊆ s) (ha : Set.InjOn a s)
    (F G : ℂ[X]) (R : ℝ[X]) (j : ℕ)
    (hi : lift ((nodal s a)^(j+1) * nodal marked a) ∣ F*G-1)
    (hn : ∀ i ∈ s, F.eval ↑(a i) ≠ 0)
    (hr : ∀ i ∈ marked, (F.eval ↑(a i)).im = 0) :
    let A := nodal s a
    let B := A^(j+1) * nodal marked a
    let w := fun i ↦ kappa s marked a F (j+1) i * R.eval (a i)
    A^2 * imag (block (lift B) (lift A) G (lift R) j) =
      B * (A * NodeMoments.numerator s a w 0) := by
  let A := nodal s a
  let D := nodal marked a
  have hf : lift (A^(j+1)*D) = (lift A)^j * lift (A*D) := by
    simp only [lift, Polynomial.map_mul, Polynomial.map_pow, pow_succ, mul_assoc]
  have hinv := (show lift (A*D) ∣ lift (A^(j+1)*D) by
    rw [hf]; exact dvd_mul_left _ _).trans hi
  let S := (lift R*G^(j+1)) %ₘ lift (A*D)
  have hrt := reconstruct_hermite hsub ha F S R (j+1) hn hr
    (reduced_congruence hinv (lift R) (j+1))
    (degree_modByMonic_lt _ ((nodal_monic.mul nodal_monic).map _))
  change A^2 * imag (block (lift (A^(j+1)*D)) (lift A) G (lift R) j) = _
  rw [hf, factor_block (nodal_monic.map _) ((nodal_monic.mul nodal_monic).map _),
    ← Polynomial.map_pow, imag_mul_lift]
  change A^2 * (A^j * imag S) = _
  rw [hrt]
  change A^2 * (A^j * (D * _)) = A^(j+1)*D*(A*_)
  ring

end

end Waterdrop.ReducedBlocks
