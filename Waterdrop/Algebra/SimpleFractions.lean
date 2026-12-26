module

public import Waterdrop.Algebra.ResidueWeights
public import Waterdrop.Algebra.SimpleRoots

/-! Partial fractions for a polynomial quotient with simple poles over an algebraically closed field.
The residues use the derivative of the original denominator. The polynomial
part accounts for arbitrary numerator degree. -/

@[expose] public noncomputable section
namespace Waterdrop.SimpleFractions
open Polynomial Lagrange Finset
open scoped Polynomial

theorem polynomial_primitive {K : Type*} [Field K] [CharZero K] (q : K[X]) :
    ∃ Q : K[X], Q.derivative = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q,by rw [derivative_add,hP,hQ]⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a/((n:K)+1)),?_⟩
    rw [derivative_monomial_succ,div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

/-- Factor over the distinct roots, keeping the leading coefficient. -/
theorem simple_factor (p : K[X]) (hp : p ≠ 0) (simple : ∀ z, p.IsRoot z → p.derivative.eval z ≠ 0) :
    p = C p.leadingCoeff * nodal p.roots.toFinset id := by
  classical
  have nd := SimpleRoots.nodup_of_simple p hp simple
  have roots := (IsAlgClosed.splits p).eq_prod_roots
  simpa only [nodal,Finset.prod,Multiset.toFinset_val,nd.dedup,id_eq] using roots

theorem decompose (p H : K[X]) (hp : p ≠ 0) (simple : ∀ z, p.IsRoot z → p.derivative.eval z ≠ 0) :
    ∃ Q : K[X], ∀ w : K, p.eval w ≠ 0 →
      H.eval w / p.eval w = Q.eval w + ∑ z ∈ p.roots.toFinset, (H.eval z / p.derivative.eval z) / (w-z) := by
  classical
  let S := p.roots.toFinset
  let A := nodal S id
  let r := fun z : K => H.eval z / p.derivative.eval z
  let N := NodeMoments.numerator S id r 0
  let k := p.leadingCoeff
  have hk : k ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have fact : p = C k * A := simple_factor p hp simple
  have hz (z : K) (h : z ∈ S) : p.IsRoot z := (mem_roots hp).mp (Multiset.mem_toFinset.mp h)
  have atNode (z : K) (h : z ∈ S) : N.eval z = r z * A.derivative.eval z := by
    change (NodeMoments.numerator S id r 0).eval z = _
    rw [NodeMoments.numerator,eval_finsetSum,Finset.sum_eq_single_of_mem z h]
    · have d : A.derivative.eval z = (nodal (S.erase z) id).eval z :=
        eval_nodal_derivative_eval_node_eq (v := id) h
      simp [d]
    · intro y _ ne
      have zero : (nodal (S.erase y) id).eval z = 0 :=
        eval_nodal_at_node (v := id) (Finset.mem_erase.mpr ⟨ne.symm,h⟩)
      simp [zero]
  have divides : A ∣ H-C k*N := by
    apply ResidueWeights.nodal_dvd_of_vanishing (Function.injective_id.injOn)
    intro z hzS
    have deriv : p.derivative.eval z = k * A.derivative.eval z := by
      conv_lhs => rw [fact,derivative_C_mul,eval_mul,eval_C]
    simp only [eval_sub,eval_mul,eval_C,atNode z hzS,id_eq]
    dsimp [r]
    field_simp [simple z (hz z hzS)]
    rw [deriv]
    ring
  obtain ⟨B,hB⟩ := divides
  refine ⟨C k⁻¹*B,?_⟩
  intro w hw
  have a : A.eval w ≠ 0 := by
    rw [fact,eval_mul,eval_C] at hw
    exact right_ne_zero_of_mul hw
  have away (z : K) (h : z ∈ S) : w ≠ z := fun eq => hw (eq ▸ hz z h)
  have sums := NodeMoments.eval_top S id r (x := w) away
  change (-(A*N)).eval w = -(A.eval w)^2 * ∑ z ∈ S, r z/(w-z) at sums
  rw [eval_neg,eval_mul] at sums
  have partialSum : N.eval w = A.eval w * ∑ z ∈ S, r z/(w-z) := by
    apply mul_left_cancel₀ a
    linear_combination -sums
  have eq := congrArg (eval w) hB
  simp only [eval_sub,eval_mul,eval_C] at eq
  change H.eval w / p.eval w = (C k⁻¹*B).eval w + ∑ z ∈ S, r z/(w-z)
  rw [fact,eval_mul,eval_mul,eval_C,eval_C]
  field_simp [a,hk]
  linear_combination eq + k*partialSum

end Waterdrop.SimpleFractions
