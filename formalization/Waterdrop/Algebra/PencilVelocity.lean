module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic

/-! The exact derivative identity of a root of a linear polynomial pencil. -/

@[expose] public noncomputable section
namespace Waterdrop
open Polynomial Filter
open scoped Polynomial Topology

/-- The implicit root velocity times the spatial derivative is the nodal
factor. A nonzero nodal value certifies simplicity of the actual root. -/
theorem linear_pencil_velocity {K : Type*} [NontriviallyNormedField K] (F A : K[X])
    {w : K → K} {t : K} (hw : DifferentiableAt K w t)
    (root : ∀ᶠ u in 𝓝 t, (F-C u*A).IsRoot (w u)) :
    (F-C t*A).derivative.eval (w t) * deriv w t = A.eval (w t) := by
  have eqn : (fun u => F.eval (w u)-u*A.eval (w u)) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [root] with u hu
    simpa only [IsRoot.def,eval_sub,eval_mul,eval_C] using hu
  have d := ((F.hasDerivAt (w t)).comp t hw.hasDerivAt).sub
    ((hasDerivAt_id t).mul ((A.hasDerivAt (w t)).comp t hw.hasDerivAt))
  have z := d.deriv
  change deriv (fun u => F.eval (w u)-u*A.eval (w u)) t = _ at z
  rw [eqn.deriv_eq,deriv_const] at z
  simp only [Function.comp_apply,id_eq,one_mul] at z
  simp only [derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add,eval_sub,eval_mul,eval_C]
  linear_combination -z

end Waterdrop
