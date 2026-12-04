module

public import Waterdrop.Algebra.ResidueScales
public import Waterdrop.Pencil.WindowPeriod

/-! The exact residue of the constructed pencil at its selected moving
root, in the coordinates of (B.1). -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Finset Filter Complex Set ResidueWeights
open scoped Polynomial Topology

def suffixNodes (n k : ℕ) := Finset.Ico (n-k) n
def nodeIndicator (J : Finset ℕ) (i : ℕ) : ℕ := if i ∈ J then 1 else 0
def residueOrder (n L k i : ℕ) :=
  L + nodeIndicator (markedNodes n) i - nodeIndicator (suffixNodes n k) i
def multiplicity (n L k i : ℕ) := residueOrder n L k i + 1
def residueScale (n L k q h : ℕ) (τ : ℝ) : ℝ :=
  ResidueScales.rho n q h (residueOrder n L k h) (multiplicity n L k) (fun i => nodeSign n (i+1)) τ

def spatialSlope (n s h : ℕ) (η γ τ t : ℝ) (v : ℂ) : ℂ :=
  deriv (normalized n s h (platform n η) (fun i => (nodeSign n (i+1):ℂ)) γ τ t) v

/-- All factors in (B.1) after the interpolation quotient. -/
def residueProfile (n s L k q h : ℕ) (η γ τ t : ℝ) (v : ℂ) : ℂ :=
  let m := multiplicity n L k
  let c := fun i => (nodeSign n (i+1):ℂ)
  v^(ResidueScales.d q h m) / ((v-c h)^(residueOrder n L k h) *
    spatialSlope n s h η γ τ t v * ResidueScales.units n h m c (τ:ℂ) v)

private theorem subset_product {S : Finset ℕ} {n : ℕ} (hS : S ⊆ range n) (f : ℕ → ℂ) :
    (∏ i ∈ S, f i) = ∏ i ∈ range n, f i ^ nodeIndicator S i := by
  have e (i : ℕ) : f i^nodeIndicator S i = if i ∈ S then f i else 1 := by
    by_cases hi : i ∈ S <;> simp [nodeIndicator,hi]
  simp only [e,prod_ite_mem,Finset.inter_eq_right.mpr hS]

private theorem fixed_factors {n L k h : ℕ} (hh : h<n) (hL : 0<L) (τ : ℝ) (w : ℂ) :
    let a := fun i => (fixedNode n τ i : ℂ)
    let f := fun i => w-a i
    let m := multiplicity n L k
    (lift (fixedDivisor n L τ)).eval w * (nodal ((range n).erase h) a).eval w =
      (nodal (suffixNodes n k) a).eval w *
        ((∏ i ∈ range h, f i^m i) * f h^(residueOrder n L k h) *
          ∏ i ∈ Ico (h+1) n, f i^m i) := by
  dsimp only
  let f := fun i => w-(fixedNode n τ i:ℂ)
  let m := multiplicity n L k
  let J := suffixNodes n k
  have hJ : J ⊆ range n := fun i hi => mem_range.mpr (mem_Ico.mp hi).2
  let b := fun i => if i=h then residueOrder n L k i else m i
  have split : ∏ i ∈ range n, f i^b i =
      (∏ i ∈ range h, f i^m i) * f h^(residueOrder n L k h) * ∏ i ∈ Ico (h+1) n, f i^m i := by
    rw [ResidueScales.split_prod hh]
    have leftEq := prod_congr (s₁ := range h) rfl (fun i hi =>
      show f i^b i = f i^m i by simp [b,(mem_range.mp hi).ne])
    have rightEq := prod_congr (s₁ := Ico (h+1) n) rfl (fun i hi =>
      show f i^b i = f i^m i by simp [b,show i≠h by have := (mem_Ico.mp hi).1; omega])
    rw [leftEq,rightEq]
    simp [b]
  rw [fixedDivisor_eq,eval_mul,eval_pow]
  simp only [nodePolynomial,eval_nodal]
  change (∏ i ∈ range n, f i)^L * (∏ i ∈ markedNodes n, f i) *
      (∏ i ∈ (range n).erase h, f i) = (∏ i ∈ J, f i) * _
  have hM : markedNodes n ⊆ range n := filter_subset ..
  rw [← split,← Finset.prod_pow,subset_product (S := markedNodes n) hM f,
    subset_product (erase_subset h (range n)) f,subset_product hJ f,
    ← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  simp only [← pow_add]
  congr 1
  by_cases he : i=h <;> simp [b,m,multiplicity,residueOrder,nodeIndicator,J,he,hi] <;>
    split_ifs <;> omega

theorem multiplicity_budget (n L k : ℕ) :
    ∑ i ∈ range n, multiplicity n L k i ≤ (L+1)*n + (markedNodes n).card := by
  have count : ∑ i ∈ range n, nodeIndicator (markedNodes n) i = (markedNodes n).card := by
    have sub : markedNodes n ⊆ range n := filter_subset ..
    simp [nodeIndicator,Finset.inter_eq_right.mpr sub]
  calc
    _ ≤ ∑ i ∈ range n, ((L+1)+nodeIndicator (markedNodes n) i) := by
      apply sum_le_sum
      intro i _
      unfold multiplicity residueOrder
      omega
    _ = _ := by rw [sum_add_distrib,count]; simp [Nat.mul_comm]

theorem residue_budget_at {n L k q h : ℕ} (hh : h<n)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q) :
    (∑ i ∈ range h, multiplicity n L k i) + residueOrder n L k h < q+1 := by
  have bound := sum_le_sum_of_subset_of_nonneg (range_mono (by omega : h+1 ≤ n))
    (fun _ _ _ => Nat.zero_le _) (f := multiplicity n L k)
  rw [sum_range_succ,multiplicity] at bound
  omega

theorem residueScale_cast (n L k q h : ℕ) (τ : ℝ) :
    (residueScale n L k q h τ : ℂ) =
      ResidueScales.rho n q h (residueOrder n L k h) (multiplicity n L k)
        (fun i => (nodeSign n (i+1):ℂ)) (τ:ℂ) := by
  simp [residueScale,ResidueScales.rho,Complex.ofReal_prod]

theorem residueScale_ne {n L k q h : ℕ} {τ : ℝ} (ht : τ ≠ 0) : residueScale n L k q h τ ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (pow_ne_zero _ ht)) (prod_ne_zero_iff.mpr fun _ _ =>
    pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero (nodeSign_ne n _) (pow_ne_zero _ ht))))

/-- (B.1) at the actual moving pole. The numerator is the lifted real
polynomial X^q P_k and the spatial prime is the derivative in v. -/
theorem movingResidue_normalization {n s L k q h : ℕ} (hh : h<n) (hL : 0<L)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q)
    {η γ τ t : ℝ} (ht : τ ≠ 0) (p : ℝ → ℝ[X])
    (root : (pencilAt n s η γ τ t).IsRoot (movingPole n s h η γ τ t))
    (away : ∀ i<n, movingPole n s h η γ τ t ≠ (fixedNode n τ i:ℂ))
    (hv : movingValue n s h η γ τ t ≠ 0) :
    let v := movingValue n s h η γ τ t
    movingResidue n s L h η γ τ t (lift (X^q*p τ)) / (residueScale n L k q h τ : ℂ) =
      UniformScales.ratio n k h (fun i => nodeSign n (i+1)) p τ v *
        residueProfile n s L k q h η γ τ t v := by
  let v := movingValue n s h η γ τ t
  let w := movingPole n s h η γ τ t
  let a := fun i => (fixedNode n τ i : ℂ)
  let c := fun i => (nodeSign n (i+1):ℂ)
  let N := (nodal ((range n).erase h) a).eval w
  let J := (nodal (suffixNodes n k) a).eval w
  let D := spatialSlope n s h η γ τ t v
  let m := multiplicity n L k
  let f := fun i => w-a i
  let B := (lift (fixedDivisor n L τ)).eval w
  have castNode (i : ℕ) : a i = c i * (τ:ℂ)^(n-i) := by
    simp [a,c,fixedNode,SeparatedMoments.node]
  have rep (i : ℕ) (hi : i<n) : w ≠ c i*(τ:ℂ)^(n-i) := castNode i ▸ away i hi
  have der := scaled_pencil_derivative s hh (platform n η) c γ t v (ofReal_ne_zero.mpr ht) rep root
  dsimp only at der
  rw [show (fun i => c i*(τ:ℂ)^(n-i)) = a from funext (fun i => (castNode i).symm)] at der
  change (pencilAt n s η γ τ t).derivative.eval w = N*D at der
  have evalR : (lift (X^q*p τ)).eval w = (p τ).eval₂ ofRealHom w * w^q := by
    simp [ResidueWeights.lift,eval_map,mul_comm]
  have fac := fixed_factors (k := k) hh hL τ w
  let H := (∏ i ∈ range h, f i^m i)*f h^(residueOrder n L k h)*∏ i ∈ Ico (h+1) n, f i^m i
  change B*N=J*H at fac
  have sc := ResidueScales.factor m c hh (Nat.lt_succ_iff.mp (residue_budget_at hh budget))
    (ofReal_ne_zero.mpr ht) hv (fun i _ => ofReal_ne_zero.mpr (nodeSign_ne n (i+1))) D
  dsimp only at sc
  simp_rw [← castNode] at sc
  change w^q/(H*D)/_ = residueProfile n s L k q h η γ τ t v at sc
  change (lift (X^q*p τ)).eval w / (B*(pencilAt n s η γ τ t).derivative.eval w) / _ =
    ((p τ).eval₂ ofRealHom w/J)*_
  rw [evalR,der,← mul_assoc B N,fac,mul_assoc J H,← sc,residueScale_cast]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Waterdrop.Pencil
