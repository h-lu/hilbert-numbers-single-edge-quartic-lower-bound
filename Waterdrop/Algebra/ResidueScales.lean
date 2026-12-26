module

public import Waterdrop.Algebra.SeparatedProducts

/-! Factoring a product of moving-pole denominators in a geometric hierarchy.
All indices are zero based. The factors on either side of the selected
label have regular limits at scale zero. -/

@[expose] public noncomputable section
namespace Waterdrop.ResidueScales
open Finset Filter
open scoped Topology

def innerUnit {K : Type*} [Field K] (c : ℕ → K) (h i : ℕ) (τ v : K) : K :=
  1 - c i*τ^(h-i)/v

def outerUnit {K : Type*} [Field K] (c : ℕ → K) (h i : ℕ) (τ v : K) : K :=
  1 - τ^(i-h)*v/c i

def units {K : Type*} [Field K] (n h : ℕ) (m : ℕ → ℕ) (c : ℕ → K) (τ v : K) : K :=
  (∏ i ∈ range h, innerUnit c h i τ v ^ m i) *
    ∏ i ∈ Ico (h+1) n, outerUnit c h i τ v ^ m i

def d (q h : ℕ) (m : ℕ → ℕ) := q - ∑ i ∈ range h, m i

def rho {K : Type*} [Field K] (n q h l : ℕ) (m : ℕ → ℕ) (c : ℕ → K) (τ : K) : K :=
  (τ^(n-h))^(d q h m-l) / ∏ i ∈ Ico (h+1) n, (-(c i*τ^(n-i)))^(m i)

theorem split_prod {M : Type*} [CommMonoid M] {h n : ℕ} (hh : h<n) (f : ℕ → M) :
    ∏ i ∈ range n, f i = (∏ i ∈ range h, f i) * f h * ∏ i ∈ Ico (h+1) n, f i := by
  rw [← prod_range_succ,prod_range_mul_prod_Ico _ (by omega)]

/-- The exact two separated products in (B.1), for arbitrary multiplicities
and a pole of order l at the central label. -/
theorem factor {K : Type*} [Field K] {n q h l : ℕ} (m : ℕ → ℕ) (c : ℕ → K)
    (hh : h<n) (budget : (∑ i ∈ range h, m i)+l ≤ q) {τ v : K}
    (ht : τ ≠ 0) (hv : v ≠ 0) (hc : ∀ i<n, c i ≠ 0) (D : K) :
    let w := τ^(n-h)*v
    let a := fun i => c i*τ^(n-i)
    w^q / (((∏ i ∈ range h, (w-a i)^m i) * (w-a h)^l *
      ∏ i ∈ Ico (h+1) n, (w-a i)^m i) * D) / rho n q h l m c τ =
      v^(d q h m) / ((v-c h)^l*D*units n h m c τ v) := by
  let e := τ^(n-h)
  let w := e*v
  let a := fun i => c i*τ^(n-i)
  let b := ∑ i ∈ range h, m i
  have he : e ≠ 0 := pow_ne_zero _ ht
  have hw : w ≠ 0 := mul_ne_zero he hv
  have inner (i : ℕ) (hi : i ∈ range h) : w-a i = w*innerUnit c h i τ v := by
    have hin := mem_range.mp hi
    have p : n-i = (n-h)+(h-i) := by omega
    dsimp [w,e,a,innerUnit]
    rw [p,pow_add]
    field_simp
  have outer (i : ℕ) (hi : i ∈ Ico (h+1) n) :
      w-a i = (-a i)*outerUnit c h i τ v := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    have p : n-h = (n-i)+(i-h) := by omega
    dsimp [w,e,a,outerUnit]
    rw [p,pow_add]
    field_simp [hc i hr]
    ring
  have central : w-a h = e*(v-c h) := by dsimp [w,e,a]; ring
  have leftP : ∏ i ∈ range h, (w-a i)^m i = w^b * ∏ i ∈ range h, innerUnit c h i τ v ^ m i := by
    rw [prod_congr rfl (fun i hi => congrArg (· ^ m i) (inner i hi))]
    simp only [mul_pow,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,b]
  let A := ∏ i ∈ Ico (h+1) n, (-a i)^m i
  have nA : A ≠ 0 := prod_ne_zero_iff.mpr fun i hi =>
    pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero (hc i (mem_Ico.mp hi).2) (pow_ne_zero _ ht)))
  have rightP : ∏ i ∈ Ico (h+1) n, (w-a i)^m i =
      A * ∏ i ∈ Ico (h+1) n, outerUnit c h i τ v ^ m i := by
    rw [prod_congr rfl (fun i hi => congrArg (· ^ m i) (outer i hi))]
    simp only [mul_pow,prod_mul_distrib,A]
  change w^q / ((_ * (w-a h)^l * _) * D) / (e^(d q h m-l)/A) = _
  rw [leftP,rightP,central,mul_pow e (v-c h) l]
  have dq : q = b+d q h m := by dsimp [d,b]; omega
  have dl : d q h m = l+(d q h m-l) := by dsimp [d]; omega
  rw [show w^q = w^b * (e^l * e^(d q h m-l)) * v^(d q h m) by
    conv_lhs => rw [dq,pow_add,show w^(d q h m) = e^(d q h m)*v^(d q h m) by rw [← mul_pow]]
    rw [← pow_add,← dl]; ring]
  unfold units
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  conv_rhs =>
    rw [← one_mul (v ^ d q h m), ← mul_inv_cancel₀ (pow_ne_zero b hw)]
  conv_rhs =>
    rw [← one_mul (v ^ d q h m), ← mul_inv_cancel₀ (pow_ne_zero l he)]
  conv_rhs =>
    rw [← one_mul (v ^ d q h m), ← mul_inv_cancel₀ (pow_ne_zero (d q h m-l) he)]
  conv_rhs =>
    rw [← one_mul (v ^ d q h m), ← mul_inv_cancel₀ nA]
  ring

end Waterdrop.ResidueScales
