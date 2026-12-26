module

public import Waterdrop.Algebra.HermiteJet

/-! Derivative of a cleared nodal pencil at a node with vanishing jump. -/

@[expose] public noncomputable section
namespace Waterdrop.HermiteJet
open Polynomial Lagrange Finset
open scoped Polynomial

theorem cleared_derivative_ratio {ι K : Type*} [Field K] [DecidableEq ι]
    {J : Finset ι} {a : ι → K} (inj : Set.InjOn a J) (d : ι → K)
    (z : K) (tail : K[X]) {h : ι} (hh : h ∈ J) (zeroJump : d h = 0) :
    (cleared J a d z tail).derivative.eval (a h) / (nodal J a).derivative.eval (a h) =
      z+tail.eval (a h) + ∑ i ∈ J, d i * (a h / (a h-a i)) := by
  let D := (nodal J a).derivative.eval (a h)
  have nz : D ≠ 0 := by
    dsimp [D]
    rw [eval_nodal_derivative_eval_node_eq hh]
    exact eval_nodal_not_at_node fun i hi eq =>
      (mem_erase.mp hi).1 (inj hh (mem_erase.mp hi).2 eq).symm
  have term (i : ι) (hi : i ∈ J) :
      (C (d i)*X*nodal (J.erase i) a).derivative.eval (a h) =
        (d i*(a h/(a h-a i)))*D := by
    by_cases e : i=h
    · subst i
      simp [zeroJump]
    have van := eval_nodal_at_node (v := a) (mem_erase.mpr ⟨Ne.symm e,hh⟩)
    have factor := congrArg (fun p : K[X] => p.derivative.eval (a h))
      (nodal_eq_mul_nodal_erase (v := a) hi)
    have diff : a h-a i ≠ 0 := sub_ne_zero.mpr fun eq => e (inj hh hi eq).symm
    change D = _ at factor
    simp only [derivative_mul,eval_add,eval_mul,van,mul_zero,zero_add,eval_sub,eval_X,eval_C] at factor
    rw [factor,derivative_mul]
    simp only [eval_add,eval_mul,van,mul_zero,zero_add,eval_C,eval_X]
    field_simp [diff]
  apply (div_eq_iff nz).mpr
  simp only [cleared,derivative_add,derivative_sum,eval_add,eval_finsetSum]
  rw [derivative_mul,eval_add,eval_mul,eval_mul,eval_nodal_at_node hh,zero_mul,add_zero,
    eval_add,eval_C,Finset.sum_congr rfl term,← Finset.sum_mul]
  change D*(z+tail.eval (a h)) + _ = _
  ring

end Waterdrop.HermiteJet
