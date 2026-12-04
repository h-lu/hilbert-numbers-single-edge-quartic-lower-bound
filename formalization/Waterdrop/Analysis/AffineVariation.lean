module

public import Mathlib

/-! A joint coefficient tolerance for the value and ordinary derivative of
a function altered by a linear combination of two fixed C¹ functions. -/

@[expose] public noncomputable section
namespace Waterdrop.AffineVariation
open Set Filter
open scoped ContDiff Topology

theorem uniform_linear {K : Set ℝ} (compact : IsCompact K) {u v : ℝ→ℝ}
    (cu : ContinuousOn u K) (cv : ContinuousOn v K) {μ : ℝ} (pos : 0<μ) :
    ∃ δ>0, ∀ s t : ℝ, |s|<δ → |t|<δ → ∀ h∈K, |s*u h+t*v h|<μ := by
  obtain ⟨M,upper⟩ := compact.bddAbove_image (cu.abs.add cv.abs)
  let δ := μ/(|M|+1)
  have den : 0 < |M|+1 := by positivity
  have dp : 0<δ := div_pos pos den
  refine ⟨δ,dp,?_⟩
  intro s t hs ht h hh
  have bound : |u h|+|v h|≤M := upper (mem_image_of_mem _ hh)
  calc
    |s*u h+t*v h| ≤ |s*u h|+|t*v h| := abs_add_le ..
    _ ≤ δ*|u h|+δ*|v h| := by rw [abs_mul,abs_mul]; gcongr
    _ = δ*(|u h|+|v h|) := (mul_add ..).symm
    _ < δ*(|M|+1) := mul_lt_mul_of_pos_left (lt_of_le_of_lt bound (by linarith [le_abs_self M])) dp
    _ = μ := div_mul_cancel₀ _ den.ne'

/-- One radius works simultaneously for both coefficients, every energy
in a compact set, and both C¹ errors. An identity on the ambient open
interval is enough to compute the ordinary derivative at its points. -/
theorem uniform_C1 {K I : Set ℝ} (compact : IsCompact K) (inside : K⊆I) (op : IsOpen I)
    {f u v : ℝ→ℝ} (cf : ContDiffOn ℝ 1 f I) (cu : ContDiffOn ℝ 1 u I) (cv : ContDiffOn ℝ 1 v I)
    {μ : ℝ} (pos : 0<μ) :
    ∃ δ>0, ∀ s t : ℝ, |s|<δ → |t|<δ → ∀ F : ℝ→ℝ,
      EqOn F (fun h => f h+s*u h+t*v h) I → ∀ h∈K,
        |F h-f h|<μ ∧ |deriv F h-deriv f h|<μ := by
  obtain ⟨a,ap,value⟩ := uniform_linear compact (cu.continuousOn.mono inside) (cv.continuousOn.mono inside) pos
  obtain ⟨b,bp,slope⟩ := uniform_linear compact ((cu.continuousOn_deriv_of_isOpen op le_rfl).mono inside)
    ((cv.continuousOn_deriv_of_isOpen op le_rfl).mono inside) pos
  refine ⟨min a b,lt_min ap bp,?_⟩
  intro s t hs ht F agree h hh
  have ds (w : ℝ→ℝ) (cw : ContDiffOn ℝ 1 w I) : HasDerivAt w (deriv w h) h :=
    ((cw.contDiffAt (op.mem_nhds (inside hh))).differentiableAt one_ne_zero).hasDerivAt
  have d := (((ds f cf).add ((ds u cu).const_mul s)).add ((ds v cv).const_mul t)).deriv
  have near : F =ᶠ[𝓝 h] (fun x => f x+s*u x+t*v x) := eventually_of_mem (op.mem_nhds (inside hh)) (fun _ hx => agree hx)
  rw [agree (inside hh),near.deriv_eq]
  change _ ∧ |deriv (fun x => f x+s*u x+t*v x) h-deriv f h|<μ
  rw [show deriv (fun x => f x+s*u x+t*v x) h=_ from d]
  simpa only [add_assoc,add_sub_cancel_left] using And.intro
    (value s t (hs.trans_le (min_le_left ..)) (ht.trans_le (min_le_left ..)) h hh)
    (slope s t (hs.trans_le (min_le_right ..)) (ht.trans_le (min_le_right ..)) h hh)

end Waterdrop.AffineVariation
