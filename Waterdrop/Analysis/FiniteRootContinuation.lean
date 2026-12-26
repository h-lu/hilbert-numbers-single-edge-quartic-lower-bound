module

public import Waterdrop.Analysis.CompactBranch
public import QuarticHilbert.RootContinuation
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Persistence of a finite set of simple complex roots in a
smooth family of polynomial evaluations. -/

@[expose] public noncomputable section
namespace Waterdrop.FiniteRootContinuation
open Filter Set Polynomial Finset
open scoped Topology Polynomial

/-- Continue all designated simple roots near one parameter. Each preserves
any property valid on a neighborhood of its original parameter and value. -/
theorem persist {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    (p : P → ℂ[X]) (base : P) (T : Finset ℂ) (prop : P → ℂ → Prop)
    (smooth : ∀ z ∈ T, ContDiffAt ℂ 1 (fun q : P × ℂ => (p q.1).eval q.2) (base,z))
    (roots : ∀ z ∈ T, (p base).IsRoot z ∧ (p base).derivative.eval z ≠ 0)
    (near : ∀ z ∈ T, ∀ᶠ q : P × ℂ in 𝓝 (base,z), prop q.1 q.2) :
    ∀ᶠ u in 𝓝 base, ∃ S : Finset ℂ, S.card = T.card ∧
      ∀ z ∈ S, (p u).IsRoot z ∧ (p u).derivative.eval z ≠ 0 ∧ prop u z := by
  classical
  have branch (z : ℂ) (hz : z ∈ T) : ∃ f : P → ℂ, f base = z ∧ ContinuousAt f base ∧
      ∀ᶠ u in 𝓝 base, (p u).IsRoot (f u) ∧ (p u).derivative.eval (f u) ≠ 0 ∧ prop u (f u) := by
    have sm := smooth z hz
    obtain ⟨zero,nonzero⟩ := roots z hz
    obtain ⟨f,atBase,regular,hf,_⟩ := QuarticHilbert.RootWindows.exists_complex_root_branch
      (g := fun q : P × ℂ => (p q.1).eval q.2) sm zero nonzero ((p base).hasDerivAt z)
    have cont : ContinuousAt (fun q : P × ℂ => (p q.1).derivative.eval q.2) (base,z) := by
      simpa only [Polynomial.deriv] using CompactBranch.continuousAt_input_deriv sm
    have graph : Tendsto (fun u => (u,f u)) (𝓝 base) (𝓝 (base,z)) := by
      rw [← atBase]
      exact (continuousAt_id.prodMk regular.continuousAt).tendsto
    refine ⟨f,atBase,regular.continuousAt,?_⟩
    filter_upwards [hf,graph.eventually (cont.eventually_ne nonzero),graph.eventually (near z hz)]
      with u hroot hs hpr
    exact ⟨hroot,hs,hpr⟩
  choose! g value continuous valid using branch
  have pair (z : ℂ) (hz : z ∈ T) (w : ℂ) (hw : w ∈ T) :
      ∀ᶠ u in 𝓝 base, z ≠ w → g z u ≠ g w u := by
    by_cases eq : z=w
    · exact .of_forall fun _ ne => (ne eq).elim
    have ne : g z base - g w base ≠ 0 := by rw [value z hz,value w hw]; exact sub_ne_zero.mpr eq
    filter_upwards [((continuous z hz).sub (continuous w hw)).eventually_ne ne] with u hu _
    exact sub_ne_zero.mp hu
  have pairs := T.eventually_all.mpr fun z hz => T.eventually_all.mpr (pair z hz)
  filter_upwards [pairs,T.eventually_all.mpr valid] with u sep good
  let labels := fun z => g z u
  have inj : Set.InjOn labels T := fun z hz w hw eq => by
    by_contra ne
    exact sep z hz w hw ne eq
  refine ⟨T.image labels,card_image_of_injOn inj,?_⟩
  intro v hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  exact good z hz

end Waterdrop.FiniteRootContinuation
