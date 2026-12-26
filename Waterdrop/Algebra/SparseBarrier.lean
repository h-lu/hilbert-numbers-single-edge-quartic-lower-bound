module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic

/-! The sparse Lagrange polynomial used for positive speed barriers.
The coefficient of its first Taylor term is exactly one. Descartes' rule
counts the positive roots with multiplicity. -/

@[expose] public noncomputable section
namespace Waterdrop.SparseBarrier
open Polynomial Finset
open scoped Polynomial

def weight (K : Type*) [Field K] {L : ℕ} (e : Fin (L+1) → ℕ) (i : Fin (L+1)) : K :=
  (L.factorial:K)/(∏ j ∈ univ.erase i, ((e i:K)-(e j:K)))

def poly (K : Type*) [Field K] {L : ℕ} (e : Fin (L+1) → ℕ) : K[X] :=
  ∑ i, C (weight K e i)*X^(e i)

theorem map_real {L : ℕ} (e : Fin (L+1) → ℕ) : (poly ℚ e).map (Rat.castHom ℝ) = poly ℝ e := by
  simp [poly,weight,Polynomial.map_sum]

theorem jet (K : Type*) [Field K] [CharZero K] {L : ℕ} (e : Fin (L+1) → ℕ)
    (inj : Function.Injective e) {k : ℕ} (hk : k≤L) :
    ((poly K e).comp (1+X)).coeff k = if k=L then 1 else 0 := by
  let v := fun i => (e i:K)
  let Q := descPochhammer K k
  have hq : Q.natDegree=k := descPochhammer_natDegree K k
  have mon : Q.Monic := monic_descPochhammer K k
  have deg : Q.degree < (univ : Finset (Fin (L+1))).card := by
    rw [degree_eq_natDegree mon.ne_zero,hq]
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hk
  have one : Function.Injective v := fun i j eq => inj (by change (e i:K)=(e j:K) at eq; exact_mod_cast eq)
  have coeff := Lagrange.coeff_eq_sum (s := univ) one.injOn deg
  simp only [card_univ,Fintype.card_fin,Nat.add_sub_cancel] at coeff
  have mul : (k.factorial:K)*((poly K e).comp (1+X)).coeff k = (L.factorial:K)*Q.coeff L := by
    rw [coeff]
    simp only [poly,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,finsetSum_coeff,coeff_C_mul,coeff_one_add_X_pow,
      Finset.mul_sum,Q,v,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,weight]
    apply sum_congr rfl
    intro i _
    ring
  by_cases eqn : k=L
  · have qc : Q.coeff L=1 := hq.trans eqn ▸ mon.coeff_natDegree
    rw [qc,mul_one,show (L.factorial:K)=(k.factorial:K) from congrArg (fun n : ℕ => (n.factorial:K)) eqn.symm] at mul
    rw [ite_eq_left eqn]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (mul.trans (mul_one _).symm)
  · rw [ite_eq_right eqn]
    rw [show Q.coeff L=0 from coeff_eq_zero_of_natDegree_lt (by omega),mul_zero] at mul
    exact (mul_eq_zero.mp mul).resolve_left (by exact_mod_cast Nat.factorial_ne_zero k)

theorem factored (K : Type*) [Field K] [CharZero K] {L : ℕ} (e : Fin (L+1) → ℕ)
    (inj : Function.Injective e) :
    ∃ R : K[X], poly K e = (X-1)^L*R ∧ R.eval 1=1 := by
  have dvd : X^(L+1) ∣ (poly K e).comp (1+X)-X^L := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [coeff_sub,jet K e inj (by omega),coeff_X_pow]
    simp [eq_comm]
  obtain ⟨Q,eqn⟩ := dvd
  have shifted : (poly K e).comp (1+X) = X^L*(1+X*Q) := by rw [pow_succ] at eqn; linear_combination eqn
  let R := (1+X*Q).comp (X-1)
  refine ⟨R,?_,by simp [R,eval_comp]⟩
  have h := congrArg (fun f : K[X] => f.comp (X-1)) shifted
  simpa [R,comp_assoc,add_comp,one_comp,X_comp,mul_comp,pow_comp] using h

theorem support_bound (K : Type*) [Field K] {L : ℕ} (e : Fin (L+1) → ℕ) :
    (poly K e).support.card ≤ L+1 := by
  have sub : (poly K e).support ⊆ univ.image e := by
    intro k hk
    by_contra out
    have ne (i : Fin (L+1)) : e i ≠ k := fun eq => out (mem_image.mpr ⟨i,mem_univ _,eq⟩)
    exact mem_support_iff.mp hk (by simp [poly,coeff_X_pow,fun i => (ne i).symm])
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem signVariations_lt_support (p : ℝ[X]) (hp : p ≠ 0) : p.signVariations+1 ≤ p.support.card := by
  by_cases hz : p.eraseLead=0
  · have iden := eraseLead_add_monomial_natDegree_leadingCoeff p
    rw [hz,zero_add] at iden
    have sv : p.signVariations=0 := iden ▸ signVariations_monomial _ _
    rw [sv,card_support_eq_one_of_eraseLead_eq_zero hp hz]
  · have inductionBound := signVariations_lt_support p.eraseLead hz
    have bound := p.signVariations_le_eraseLead_succ
    have drop := card_support_eraseLead_add_one hp
    omega
termination_by p.support.card
decreasing_by exact eraseLead_support_card_lt hp

/-- Descartes exhausts all positive roots at 1. The cofactor is strictly
positive on the positive axis, so the local Taylor normalization controls
the sign globally there. -/
theorem positive_cofactor {L : ℕ} (e : Fin (L+1) → ℕ) (inj : Function.Injective e) :
    ∃ R : ℝ[X], poly ℝ e=(X-1)^L*R ∧ R.eval 1=1 ∧ ∀ z>0, 0<R.eval z := by
  obtain ⟨R,eqn,norm⟩ := factored ℝ e inj
  have Rnz : R≠0 := by intro z; simp [z] at norm
  have nz : poly ℝ e≠0 := eqn ▸ mul_ne_zero (pow_ne_zero _ (by simpa using (X_sub_C_ne_zero (1:ℝ)))) Rnz
  have bound := (poly ℝ e).roots_countP_pos_le_signVariations
  have count := signVariations_lt_support _ nz
  have len := support_bound ℝ e
  have prod := roots_mul (p := (X-1)^L) (q := R) (eqn ▸ nz)
  have estimate : L+R.roots.countP (0<·) ≤ (poly ℝ e).signVariations := by
    nth_rw 1 [eqn] at bound
    rw [prod,roots_pow,show (X-1:ℝ[X])=X-C 1 by simp,roots_X_sub_C,Multiset.nsmul_singleton] at bound
    have cnt (n : ℕ) : (Multiset.replicate n (1:ℝ)).countP (0<·)=n := by
      induction n with
      | zero => simp
      | succ n ih => simp [Multiset.replicate_succ,ih]
    simpa [cnt] using bound
  have noRoot (z : ℝ) (pos : 0<z) : R.eval z ≠ 0 := by
    intro hz
    have hits : 0 < R.roots.countP (0<·) :=
      Multiset.countP_pos.mpr ⟨z,(mem_roots Rnz).mpr hz,pos⟩
    omega
  refine ⟨R,eqn,norm,?_⟩
  intro z pos
  by_contra! bad
  obtain ⟨y,hy,root⟩ := intermediate_value_uIcc (a := z) (b := 1) R.continuous.continuousOn
    (show (0:ℝ) ∈ Set.uIcc (R.eval z) (R.eval 1) from Set.mem_uIcc_of_le bad (by rw [norm]; norm_num))
  exact noRoot y ((lt_min pos zero_lt_one).trans_le hy.1) root

theorem signed_weight {L : ℕ} {e : Fin (L+1) → ℕ} (ordered : StrictMono e) (i : Fin (L+1)) :
    ∃ C > (0:ℝ), weight ℝ e i=(-1:ℝ)^(L-(i:ℕ))*C := by
  let l := ∏ j ∈ Iio i, ((e i:ℝ)-(e j:ℝ))
  let r := ∏ j ∈ Ioi i, ((e j:ℝ)-(e i:ℝ))
  have left : 0<l := prod_pos fun j hj => sub_pos.mpr (by exact_mod_cast ordered (mem_Iio.mp hj))
  have right : 0<r := prod_pos fun j hj => sub_pos.mpr (by exact_mod_cast ordered (mem_Ioi.mp hj))
  have split : univ.erase i = Iio i ∪ Ioi i := by
    ext j
    simp only [mem_erase,mem_univ,and_true,mem_union,mem_Iio,mem_Ioi,ne_iff_lt_or_gt]
  have disjoint : Disjoint (Iio i) (Ioi i) :=
    disjoint_left.mpr fun _ a b => (mem_Iio.mp a).asymm (mem_Ioi.mp b)
  have upper : (∏ j ∈ Ioi i, ((e i:ℝ)-(e j:ℝ))) = (-1:ℝ)^(L-(i:ℕ))*r := by
    calc
      _ = ∏ j ∈ Ioi i, (-1:ℝ)*((e j:ℝ)-e i) := prod_congr rfl fun _ _ => by ring
      _ = _ := by rw [prod_mul_distrib,prod_const,Fin.card_Ioi]; rfl
  refine ⟨(L.factorial:ℝ)/(l*r),div_pos (by positivity) (mul_pos left right),?_⟩
  rw [weight,split,prod_union disjoint,upper]
  change _/(l*((-1:ℝ)^_*r)) = _
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_neg,inv_one]
  ring

/-- Alternating index parity makes every summand nonnegative on the
negative axis. The constant summand is strictly positive also at zero. -/
theorem negative_axis {L : ℕ} {e : Fin (L+1) → ℕ} (ordered : StrictMono e) (even : Even L)
    (parity : ∀ i, e i%2=(i:ℕ)%2) (first : e 0=0) {z : ℝ} (hz : z≤0) :
    0<(poly ℝ e).eval z := by
  have term (i : Fin (L+1)) : ∃ c>0, weight ℝ e i*z^(e i) = c*(-z)^(e i) := by
    obtain ⟨c,hc,eqn⟩ := signed_weight ordered i
    have par : Even (L-i+e i) := Nat.even_iff.mpr (by have := Nat.even_iff.mp even; have := parity i; omega)
    refine ⟨c,hc,?_⟩
    have sign := par.neg_one_pow (α := ℝ)
    rw [pow_add] at sign
    calc
      _ = (((-1:ℝ)^(L-(i:ℕ))*(-1:ℝ)^(e i))*c)*(-z)^(e i) := by
        rw [eqn,show z^e i = (-1:ℝ)^(e i)*(-z)^(e i) from by rw [← mul_pow]; simp]; ring
      _ = _ := by rw [sign,one_mul]
  simp only [poly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  apply sum_pos'
  · intro i _
    obtain ⟨c,hc,h⟩ := term i
    rw [h]
    exact mul_nonneg hc.le (pow_nonneg (neg_nonneg.mpr hz) _)
  · obtain ⟨c,hc,h⟩ := term 0
    exact ⟨0,mem_univ _,h ▸ by simpa [first] using hc⟩

end Waterdrop.SparseBarrier
