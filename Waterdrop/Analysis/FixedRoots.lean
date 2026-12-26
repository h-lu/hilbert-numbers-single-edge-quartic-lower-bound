module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic

/-! A convex polynomial with two chord roots and compact persistence of
simple roots fixed by an affine perturbation. -/

@[expose] public noncomputable section
namespace Waterdrop.FixedRoots
open Set Filter Polynomial
open scoped Topology Polynomial

theorem two_roots {f : ℝ[X]} {a b : ℝ} (ab : a<b)
    (ends : f.eval a=0 ∧ f.eval b=0) (mono : StrictMono f.derivative.eval) :
    ∃ h∈Ioo a b, f.derivative.eval h=0 ∧ f.eval h<0 ∧
      (∀ x, f.derivative.eval x=0 ↔ x=h) ∧
      ∀ x, f.eval x=0 ↔ x=a ∨ x=b := by
  obtain ⟨h,hab,zero⟩ := exists_hasDerivAt_eq_zero ab f.continuous.continuousOn
    (ends.1.trans ends.2.symm) (fun x _ => f.hasDerivAt x)
  have left : StrictAntiOn f.eval (Iic h) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic _) f.continuous.continuousOn
    intro x hx
    rw [interior_Iic] at hx
    rw [f.deriv,← zero]
    exact mono hx
  have right : StrictMonoOn f.eval (Ici h) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) f.continuous.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    rw [f.deriv,← zero]
    exact mono hx
  refine ⟨h,hab,zero,(left hab.1.le (le_refl h) hab.1).trans_eq ends.1,fun x => ⟨fun eq =>
    mono.injective (eq.trans zero.symm),fun e => e ▸ zero⟩,?_⟩
  intro x
  constructor
  · intro eq
    rcases le_total x h with lo|hi
    · exact Or.inl (left.injOn lo hab.1.le (eq.trans ends.1.symm))
    · exact Or.inr (right.injOn hi hab.2.le (eq.trans ends.2.symm))
  · rintro (rfl|rfl)
    exact ends.1
    exact ends.2

theorem compact_affine {f g : ℝ[X]} {K : Set ℝ} (compact : IsCompact K)
    (simple : ∀ x∈K, f.eval x=0 → f.derivative.eval x≠0 ∧ g.eval x=0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x∈K, f.eval x+t*g.eval x=0 ↔ f.eval x=0 := by
  apply compact.eventually_forall_of_forall_eventually
  intro r hr
  by_cases base : f.eval r=0
  · obtain ⟨reg,fix⟩ := simple r hr base
    obtain ⟨a,fa⟩ := dvd_iff_isRoot.mpr base
    obtain ⟨b,gb⟩ := dvd_iff_isRoot.mpr fix
    have nz : a.eval r≠0 := by simpa [fa,derivative_mul] using reg
    have ct : Continuous (fun w : ℝ×ℝ => a.eval w.2+w.1*b.eval w.2) := by fun_prop
    have keep := ct.continuousAt (x:=(0,r)) |>.eventually_ne (by simpa using nz : a.eval r+0*b.eval r≠0)
    have ref : ∀ᶠ w : ℝ×ℝ in 𝓝 (0,r), a.eval w.2≠0 :=
      (continuous_snd.tendsto (0,r)).eventually (a.continuous.continuousAt.eventually_ne nz)
    filter_upwards [keep,ref] with w hw ha
    constructor
    · intro eq
      have prod : (w.2-r)*(a.eval w.2+w.1*b.eval w.2)=0 := by
        simpa [fa,gb,mul_add,mul_left_comm,mul_assoc] using eq
      have wr : w.2=r := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (by assumption))
      exact wr ▸ base
    · intro eq
      simp only [fa,eval_mul,eval_sub,eval_X,eval_C] at eq
      have wr : w.2=r := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by assumption))
      simp [wr,base,fix]
  · have ct : Continuous (fun w : ℝ×ℝ => f.eval w.2+w.1*g.eval w.2) := by fun_prop
    have keep := ct.continuousAt (x:=(0,r)) |>.eventually_ne (by simpa using base : f.eval r+0*g.eval r≠0)
    have ref : ∀ᶠ w : ℝ×ℝ in 𝓝 (0,r), f.eval w.2≠0 :=
      (continuous_snd.tendsto (0,r)).eventually (f.continuous.continuousAt.eventually_ne base)
    filter_upwards [keep,ref] with w hw h using iff_of_false hw h

end Waterdrop.FixedRoots
