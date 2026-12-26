module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Degree.Support

/-! Polynomial traces on the two sheared edges in Lemma 2.1. The coefficient
ring is independent of the two spatial variables used by `totalDegree`. -/

@[expose] public section

namespace QuarticHilbert

open MvPolynomial

abbrev Plane (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R

variable {R : Type*} [CommRing R]

/-- Restriction to the graph of the polynomial x ↦ x^m + side. -/
noncomputable def edgeTrace (m : ℕ) (side : R) : Plane R →+* Polynomial R :=
  eval₂Hom Polynomial.C fun i =>
    if i = 0 then Polynomial.X else Polynomial.X ^ m + Polynomial.C side

/-- The box coordinate v in the physical plane. -/
noncomputable def transverse (m : ℕ) : Plane R := X 1 - X 0 ^ m

private theorem trace_transverse (m : ℕ) (side : R) :
    edgeTrace m side (transverse m) = Polynomial.C side := by
  simp [transverse, edgeTrace]

noncomputable def edgeLift (m : ℕ) (side : R) (p : Polynomial R) : Plane R :=
  ∑ q ∈ Finset.range (p.natDegree + 1),
    C (p.coeff q) * (X 0 ^ (q % m) * (X 1 - C side) ^ (q / m))

theorem trace_edgeLift (m : ℕ) (side : R) (p : Polynomial R) :
    edgeTrace m side (edgeLift m side p) = p := by
  rw [edgeLift, map_sum]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro q _
  simp [edgeTrace, ← pow_mul, ← pow_add, Nat.mod_add_div]

noncomputable def twoEdgeLift (m : ℕ) (lower upper : Polynomial R) : Plane R :=
  (1 - transverse m) * edgeLift m 0 lower + transverse m * edgeLift m 1 upper

theorem trace_twoEdgeLift_lower (m : ℕ) (lower upper : Polynomial R) :
    edgeTrace m 0 (twoEdgeLift m lower upper) = lower := by
  simp [twoEdgeLift, trace_transverse, trace_edgeLift]

theorem trace_twoEdgeLift_upper (m : ℕ) (lower upper : Polynomial R) :
    edgeTrace m 1 (twoEdgeLift m lower upper) = upper := by
  simp [twoEdgeLift, trace_transverse, trace_edgeLift]

variable [Nontrivial R]

theorem totalDegree_edgeLift {m : ℕ} (hm : 0 < m) (side : R) (p : Polynomial R)
    (hp : p.natDegree ≤ m * m) : (edgeLift m side p).totalDegree ≤ 2 * m := by
  apply totalDegree_finsetSum_le
  intro q hq
  have hqm : q ≤ m * m := (Nat.le_of_lt_succ (Finset.mem_range.mp hq)).trans hp
  have hdiv : q / m ≤ m := (Nat.div_le_div_right hqm).trans_eq (Nat.mul_div_cancel_left m hm)
  have hsub : (X 1 - C side : Plane R).totalDegree ≤ 1 :=
    (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
  have hpow : ((X 1 - C side : Plane R) ^ (q / m)).totalDegree ≤ q / m := by
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hsub).trans_eq (Nat.mul_one _))
  calc
    _ ≤ (C (p.coeff q) : Plane R).totalDegree +
        (X 0 ^ (q % m) * (X 1 - C side) ^ (q / m) : Plane R).totalDegree := totalDegree_mul _ _
    _ ≤ q % m + q / m := by
      simpa only [totalDegree_C, Nat.zero_add, totalDegree_X_pow] using
        (totalDegree_mul (X 0 ^ (q % m) : Plane R) ((X 1 - C side) ^ (q / m))).trans
          (Nat.add_le_add_left hpow _)
    _ ≤ m + m := Nat.add_le_add (Nat.mod_lt q hm).le hdiv
    _ = 2 * m := (Nat.two_mul m).symm

theorem totalDegree_twoEdgeLift {m : ℕ} (hm : 0 < m) (lower upper : Polynomial R)
    (hl : lower.natDegree ≤ m * m) (hu : upper.natDegree ≤ m * m) :
    (twoEdgeLift m lower upper).totalDegree ≤ 3 * m := by
  have hv : (transverse (R := R) m).totalDegree ≤ m := by
    apply (totalDegree_sub _ _).trans
    simp only [totalDegree_X, totalDegree_X_pow, max_le_iff]
    omega
  have h1v : (1 - transverse (R := R) m).totalDegree ≤ m :=
    (totalDegree_sub _ _).trans (max_le (by simp) hv)
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add h1v
        (totalDegree_edgeLift hm 0 lower hl)).trans_eq (by omega))
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add hv
        (totalDegree_edgeLift hm 1 upper hu)).trans_eq (by omega))

/-- Lifting the constant and linear coefficients separately gives one affine
family for every input t, with a spatial degree bound on both coefficients. -/
theorem exists_affine_twoEdgeLift {m : ℕ} (hm : 0 < m)
    (a₀ a₁ b₀ b₁ : Polynomial R)
    (ha₀ : a₀.natDegree ≤ m * m) (ha₁ : a₁.natDegree ≤ m * m)
    (hb₀ : b₀.natDegree ≤ m * m) (hb₁ : b₁.natDegree ≤ m * m) :
    ∃ A B : Plane R, A.totalDegree ≤ 3 * m ∧ B.totalDegree ≤ 3 * m ∧
      ∀ t : R, (A + C t * B).totalDegree ≤ 3 * m ∧
        edgeTrace m 0 (A + C t * B) = a₀ + Polynomial.C t * b₀ ∧
        edgeTrace m 1 (A + C t * B) = a₁ + Polynomial.C t * b₁ := by
  refine ⟨twoEdgeLift m a₀ a₁, twoEdgeLift m b₀ b₁,
    totalDegree_twoEdgeLift hm _ _ ha₀ ha₁, totalDegree_twoEdgeLift hm _ _ hb₀ hb₁, ?_⟩
  intro t
  constructor
  · apply (totalDegree_add _ _).trans
    apply max_le (totalDegree_twoEdgeLift hm _ _ ha₀ ha₁)
    apply (totalDegree_mul _ _).trans
    simpa only [totalDegree_C, Nat.zero_add] using totalDegree_twoEdgeLift hm _ _ hb₀ hb₁
  · simp only [map_add, map_mul, trace_twoEdgeLift_lower, trace_twoEdgeLift_upper]
    simp [edgeTrace]

end QuarticHilbert
