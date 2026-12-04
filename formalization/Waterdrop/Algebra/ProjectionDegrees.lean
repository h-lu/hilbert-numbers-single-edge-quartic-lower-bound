module

public import Waterdrop.Algebra.InputDegree

/-! The spatial degrees of the quadratic speed, its derivative and the
Hermite projection. Coefficient convolution detects the absent top imaginary
block, gaining one tail degree at the penultimate input coefficient. -/

@[expose] public noncomputable section
namespace Waterdrop.Projection
open Polynomial Finset HermiteJet ResidueWeights RealAxis
open scoped Polynomial

theorem realPart_degree_le (F : ℂ[X]) : (realPart F).degree ≤ F.degree :=
  (degree_le_iff_coeff_zero ..).mpr fun i hi => by
    change (F.coeff i).re=0
    rw [coeff_eq_zero_of_degree_lt hi,Complex.zero_re]

theorem quadratic_coeff {K : Type*} [CommRing K] (u v w : K) (k : ℕ) :
    (quadratic u v w).coeff k =
      (if k=0 then u else 0)+(if 1=k then v else 0)+(if 2=k then w else 0) := by
  simp only [quadratic,coeff_add,coeff_C,coeff_monomial,Finsupp.single_apply]

/-- The weight of the i-th coefficient of |F−tA|² in the spatial coordinate. -/
def speedBound (n s i : ℕ) := 2*n+(2-i)*s

theorem speed_coefficients {A : ℝ[X]} {F : ℂ[X]} {n s : ℕ}
    (ha : A.natDegree ≤ n) (hf : F.natDegree ≤ n+s) (i : ℕ) :
    ((speed A F).coeff i).natDegree ≤ speedBound n s i ∧
      (speedDerivative A F).coeff i = ((speed A F).coeff i).derivative ∧
      (2 < i → (speed A F).coeff i=0) := by
  have re := (natDegree_le_natDegree (realPart_degree_le F)).trans hf
  have im := (natDegree_le_natDegree (degree_imag_le F)).trans hf
  have a₀ : ((realPart F)^2+(imag F)^2).natDegree ≤ 2*n+2*s := by
    apply (natDegree_add_le ..).trans
    simp only [natDegree_pow]
    omega
  have a₁ : (-2*A*realPart F).natDegree ≤ 2*n+s := by
    have h := natDegree_mul_le (p := -2*A) (q := realPart F)
    have g := natDegree_mul_le (p := (-2:ℝ[X])) (q := A)
    simp only [natDegree_neg,natDegree_ofNat,zero_add] at g
    omega
  rcases i with _|i
  · simpa [speed,speedDerivative,speedBound,quadratic_coeff] using a₀
  rcases i with _|i
  · simpa [speed,speedDerivative,speedBound,quadratic_coeff] using a₁
  rcases i with _|i
  · simp [speed,speedDerivative,speedBound,quadratic_coeff,natDegree_pow]
    omega
  · simp [speed,speedDerivative,quadratic_coeff]

theorem imaginaryJet_proper {B : ℝ[X]} (mon : B.Monic) (bd : 0<B.natDegree)
    (A R : ℝ[X]) (G : ℂ[X]) (L j : ℕ) :
    ((imaginaryJet A B G R L).coeff j).natDegree < B.natDegree := by
  rw [imaginaryJet_coeff]
  split_ifs
  · let Q := block (lift B) (lift A) G (lift R) j
    have h := (degree_imag_le Q).trans_lt (block_degree_lt _ _ _ _ j (mon.map _))
    by_cases zero : imag Q=0
    · simpa only [show imag (block _ _ _ _ j)=0 from zero,natDegree_zero] using bd
    · apply (natDegree_lt_iff_degree_lt zero).mpr
      simpa [lift,degree_map_eq_of_injective Complex.ofRealHom.injective,degree_eq_natDegree mon.ne_zero] using h
  · simpa using bd

/-- The bound N may be the constant capacity or a middle capacity. Only
the constant input coefficient sees R Im F before division by B. -/
theorem projected_block_lt {A B R : ℝ[X]} {F G : ℂ[X]} (c : ℝ) {n s L i N : ℕ}
    (hn : 0<n) (ha : A.natDegree≤n) (hf : F.natDegree≤n+s) (mon : B.Monic)
    (bd : 0<B.natDegree) (order : 2≤L) (hi : i≤L)
    (top : imag (block (lift B) (lift A) G (lift R) L)=0)
    (room : 2*n+min 2 (L+1-i)*s ≤ N)
    (source : i=0 → R.natDegree+(imag F).natDegree < B.natDegree+N) :
    ((projected A B R F G c L).coeff i).natDegree < N := by
  let S := speed A F
  let J := imaginaryJet A B G R L
  have pos : 0<N := by omega
  have cancel {j : ℕ} (above : L≤j) : J.coeff j=0 := by
    rw [show J=imaginaryJet A B G R L from rfl,imaginaryJet_coeff]
    split_ifs with h
    · exact (le_antisymm h above) ▸ top
    · rfl
  have prodBound : ((S*J).coeff i).natDegree ≤ B.natDegree+N-1 := by
    rw [coeff_mul]
    apply natDegree_sum_le_of_forall_le
    rintro ⟨a,b⟩ hab
    have sum := Finset.mem_antidiagonal.mp hab
    change a+b=i at sum
    change (S.coeff a * J.coeff b).natDegree ≤ _
    by_cases high : L≤b
    · simp [cancel high]
    by_cases exterior : 2<a
    · simp [S,(speed_coefficients ha hf a).2.2 exterior]
    have j := imaginaryJet_proper mon bd A R G L b
    have k := (speed_coefficients ha hf a).1
    have drop : (2-a)*s≤min 2 (L+1-i)*s := Nat.mul_le_mul_right _ (by omega)
    have h := natDegree_mul_le (p := S.coeff a) (q := J.coeff b)
    change (J.coeff b).natDegree < _ at j
    change (S.coeff a).natDegree ≤ 2*n+(2-a)*s at k
    omega
  have src : ((-C (R*imag F)).coeff i).natDegree ≤ B.natDegree+N-1 := by
    by_cases eqn : i=0
    · subst i
      simp only [coeff_neg,coeff_C_zero,natDegree_neg]
      have h := natDegree_mul_le (p := R) (q := imag F)
      have u := source rfl
      omega
    · simp [coeff_C,eqn]
  have rawBound : ((raw A B R F G L).coeff i).natDegree ≤ B.natDegree+N-1 := by
    rw [raw,coeff_sub]
    exact (natDegree_sub_le ..).trans (max_le src prodBound)
  have logBound : ((C (C (c/2))*(X^(L-1)*speedDerivative A F)).coeff i).natDegree < N := by
    rw [coeff_C_mul,coeff_X_pow_mul']
    split_ifs with h
    · let k := i-(L-1)
      obtain ⟨b,der,_⟩ := speed_coefficients ha hf k
      have eqn : 2-k=min 2 (L+1-i) := by dsimp [k]; omega
      have d := natDegree_derivative_le ((speed A F).coeff k)
      change (C (c/2)*(speedDerivative A F).coeff k).natDegree < N
      rw [der]
      have sc := natDegree_C_mul_le (c/2) (((speed A F).coeff k).derivative)
      change ((speed A F).coeff k).natDegree ≤ 2*n+(2-k)*s at b
      rw [eqn] at b
      omega
    · simpa using pos
  rw [projected,coeff_add]
  apply (natDegree_add_le ..).trans_lt (max_lt _ logBound)
  change (((raw A B R F G L).coeff i)/ₘ B).natDegree < N
  rw [natDegree_divByMonic _ mon]
  omega

end Waterdrop.Projection
