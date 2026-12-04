module

public import Waterdrop.Algebra.SeparatedProducts
public import Waterdrop.Pencil.WeightPhases

/-! Appendix A.2 for the actual Hermite residues of the cleared pencil.
Here q is the exponent Q−k of the monomial multiplying the interpolant. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Finset Lagrange Complex Filter Asymptotics ResidueWeights SeparatedProducts
open scoped Polynomial Topology

def signedWeight (n s L q : ℕ) (η γ τ : ℝ) (i : ℕ) : ℝ :=
  kappa (range n) (markedNodes n) (fixedNode n τ) (fixedPoly n s η γ τ) L i * (fixedNode n τ i)^q

private def slope (n : ℕ) (τ : ℝ) (i : ℕ) : ℝ :=
  (nodal (range n) (fixedNode n τ)).derivative.eval (fixedNode n τ i)

private def phase (n s L : ℕ) (η γ τ : ℝ) (i : ℕ) : ℝ :=
  if i ∈ markedNodes n then
    -(L:ℝ) * (((fixedPoly n s η γ τ).derivative.eval (fixedNode n τ i : ℂ)).im / slope n τ i) /
      (jump (platform n η) i).re^(L+1)
  else (((jump (platform n η) i)⁻¹)^L).im

private theorem scaled_inverse_im (x d : ℝ) (z : ℂ) (L : ℕ) :
    ((((x:ℂ)*(d:ℂ)*z)⁻¹)^L).im = (z⁻¹^L).im / (x^L*d^L) := by
  rw [← ofReal_mul,mul_inv_rev,mul_pow,← ofReal_inv,← ofReal_pow]
  simp only [Complex.mul_im,ofReal_im,ofReal_re,mul_zero,zero_add,inv_pow,mul_pow,div_eq_mul_inv]

private theorem weight_factorization (n s L q : ℕ) (η γ τ : ℝ) {i : ℕ} (hi : i<n) :
    let a := fixedNode n τ
    let μ := if i ∈ markedNodes n then 1 else 0
    signedWeight n s L q η γ τ i =
      phase n s L η γ τ i * (a i)^q /
        ((a i)^(L+μ) * (slope n τ i)^(L+1) *
          (nodal ((markedNodes n).erase i) a).eval (a i)) := by
  dsimp only
  by_cases hm : i ∈ markedNodes n
  · simp only [signedWeight,kappa,phase,hm,ite_true,fixedPoly_node n s η γ τ hi,
      Complex.mul_re,Complex.mul_im,ofReal_im,ofReal_re,mul_zero,zero_mul,add_zero,sub_zero,
      eval_nodal_derivative_eval_node_eq hm]
    unfold slope
    simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
    ring
  · simp only [signedWeight,kappa,phase,hm,ite_false,Nat.add_zero,fixedPoly_node n s η γ τ hi,
      scaled_inverse_im,Finset.erase_eq_of_notMem hm]
    unfold slope
    simp only [div_eq_mul_inv,mul_inv_rev,pow_succ]
    ring

private theorem phase_order {n s L i : ℕ} {η : ℝ} (γ : ℝ) (hη : 0<η) (hL : 0<L)
    (hactive : i ∉ markedNodes n → (((jump (platform n η) i)⁻¹)^L).im ≠ 0) :
    HasPowerOrder (fun τ => phase n s L η γ τ i) 0 := by
  by_cases hm : i ∈ markedNodes n
  · have dx : (jump (platform n η) i).re ≠ 0 :=
      sub_ne_zero.mpr ((center_mono n) (Nat.lt_succ_self i)).ne'
    apply HasPowerOrder.of_limit (c := -(L:ℝ)*(η*height n i)/(jump (platform n η) i).re^(L+1))
    · exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hL.ne'))
        (mul_pos hη (height_pos n i)).ne') (pow_ne_zero _ dx)
    · simpa only [phase,hm,ite_true,slope] using
        (((marked_derivative_limit (s := s) η γ hm).const_mul (-(L:ℝ))).div_const
          ((jump (platform n η) i).re^(L+1)))
  · simpa only [phase,hm,ite_false] using
      HasPowerOrder.of_limit (hactive hm) (tendsto_const_nhds (x := (((jump (platform n η) i)⁻¹)^L).im))

/-- A signed, finite, nonzero leading coefficient at exactly the exponent α_h.
The real parameter γ is arbitrary once the platform heights have been fixed. -/
theorem signedWeight_order {n s L q i : ℕ} {η : ℝ} (γ : ℝ) (hi : i<n) (hη : 0<η)
    (hL : 0<L) (hactive : i ∉ markedNodes n → (((jump (platform n η) i)⁻¹)^L).im ≠ 0) :
    HasPowerOrder (fun τ => signedWeight n s L q η γ τ i) (exponent n L q (markedNodes n) i) := by
  let t := scalePower n i
  let e := overlap n i
  let M := markedNodes n
  let μ : ℕ := if i ∈ M then 1 else 0
  have sign : ∀ j<n, nodeSign n (j+1) ≠ 0 := fun j _ => nodeSign_ne n (j+1)
  have hn : HasPowerOrder (fun τ => fixedNode n τ i) t := node_order (sign i hi)
  have hd : HasPowerOrder (fun τ => slope n τ i) (∑ j ∈ (range n).erase i, e j) := by
    simpa only [slope,eval_nodal_derivative_eval_node_eq (mem_range.mpr hi),fixedNode,e] using
      (erased_order sign hi (J := range n) (by rfl))
  have hc := erased_order sign hi (J := M) (filter_subset ..)
  have h := ((phase_order (s := s) γ hη hL hactive).mul (hn.pow q)).div
    (((hn.pow (L+μ)).mul (hd.pow (L+1))).mul hc)
  have self : e i = t := min_self _
  have full := Finset.add_sum_erase (range n) e (mem_range.mpr hi)
  have mark : (∑ j ∈ M, e j) = (μ:ℤ)*t + ∑ j ∈ M.erase i, e j := by
    by_cases hm : i ∈ M
    · simp [μ,hm,← self]
    · simp [μ,hm]
  have power : 0 + t*(q:ℤ) -
      (t*((L+μ:ℕ):ℤ)+(∑ j ∈ (range n).erase i, e j)*((L+1:ℕ):ℤ)+
        (∑ j ∈ M.erase i, e j)) = exponent n L q M i := by
    change _ = t*((q:ℤ)+1)-((L:ℤ)+1)*(∑ j ∈ range n, e j) - ∑ j ∈ M, e j
    rw [← full,self,mark]
    push_cast
    ring
  rw [← power]
  apply h.congr
  exact .of_forall fun τ => (weight_factorization n s L q η γ τ hi).symm

/-- The actual signed weights satisfy both hypotheses of Lemma 3.2 for each
fixed pencil in the indicated platform neighborhood. -/
theorem signedWeight_separation {n L q : ℕ} (hL : 0<L)
    (budget : (L+1)*n + (markedNodes n).card ≤ q) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ (s : ℕ) (γ : ℝ),
      (∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i<n, signedWeight n s L q η γ τ i ≠ 0) ∧
      ∀ i j, i<j → j<n →
        (fun τ => signedWeight n s L q η γ τ i / signedWeight n s L q η γ τ j)
          =O[𝓝[>] (0:ℝ)] (fun τ => τ) := by
  filter_upwards [self_mem_nhdsWithin,active_phases hL n] with η (hη : 0<η) active
  intro s γ
  have ord (i : ℕ) (hi : i<n) := signedWeight_order (q := q) (s := s) γ hi hη hL
    (active i (mem_range.mpr hi))
  constructor
  · have ev := (range n).eventually_all.mpr (fun i hi => (ord i (mem_range.mp hi)).eventually_ne)
    simpa only [mem_range] using ev
  · intro i j hij hj
    exact ((ord i (hij.trans hj)).div (ord j hj)).isBigO_linear
      (by have := exponent_decreases (markedNodes n) budget hij hj; omega)

end Waterdrop.Pencil
