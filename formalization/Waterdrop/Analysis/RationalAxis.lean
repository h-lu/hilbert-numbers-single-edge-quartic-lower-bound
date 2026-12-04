module

public import Waterdrop.Analysis.UpperResidues
public import Waterdrop.Algebra.SimpleFractions

/-! Subtract a regular reference from a rational differential before closing
at infinity. Values assigned at finitely many removable points do not affect the integral. -/

@[expose] public noncomputable section
namespace Waterdrop.UpperHalfPlane
open Polynomial Complex Filter Set MeasureTheory Bornology
open scoped Polynomial

theorem integral_quotient_sub_reference (p H : ℂ[X]) (ref f : ℂ → ℂ) (hp : p≠0)
    (simple : ∀ z, p.IsRoot z → p.derivative.eval z ≠ 0)
    (nonreal : ∀ z, p.IsRoot z → z.im≠0)
    (regular : ∀ w : ℂ, 0≤w.im → DifferentiableAt ℂ ref w)
    (exceptional : {w : ℂ | f w ≠ H.eval w/p.eval w-ref w}.Finite)
    (decay : QuadraticDecay f) :
    Integrable (fun x : ℝ => f x) ∧
      (∫ x : ℝ, f x) = 2*(Real.pi:ℂ)*I*∑ z ∈ p.roots.toFinset with 0<z.im,
        H.eval z/p.derivative.eval z := by
  classical
  obtain ⟨Q,partialEq⟩ := SimpleFractions.decompose p H hp simple
  let S := p.roots.toFinset
  let r := fun z => H.eval z/p.derivative.eval z
  let h := fun w => Q.eval w-ref w
  let g := fun w => h w+∑ z ∈ S, r z/(w-z)
  have bad : {w : ℂ | f w ≠ g w}.Finite := by
    apply (exceptional.union (finite_setOfPred_isRoot hp)).subset
    intro w hw
    by_contra outside
    have good := not_or.mp outside
    have same := not_ne_iff.mp good.1
    change f w = H.eval w/p.eval w-ref w at same
    exact hw (by rw [same,partialEq w good.2]; dsimp only [g,h,r,S]; ring)
  have outside : ∀ᶠ w : ℂ in cobounded ℂ, w ∉ {w : ℂ | f w ≠ g w} :=
    Bornology.isBounded_def.mp bad.isBounded
  have infEq : f =ᶠ[cobounded ℂ] g := outside.mono fun _ hfg => not_ne_iff.mp hfg
  have realBad := bad.preimage (f := ((↑) : ℝ → ℂ)) ofReal_injective.injOn
  have aeEq : (fun x : ℝ => f x) =ᵐ[volume] fun x => g x :=
    (realBad.countable.ae_notMem volume).mono fun _ hfg => not_ne_iff.mp hfg
  have offAxis (z : ℂ) (hz : z ∈ S) := nonreal z ((mem_roots hp).mp (Multiset.mem_toFinset.mp hz))
  obtain ⟨gi,eqn⟩ := integral_simple_poles S r h offAxis
    (fun w hw => (Q.hasDerivAt w).differentiableAt.sub (regular w hw)) (decay.congr infEq)
  exact ⟨gi.congr aeEq.symm,(integral_congr_ae aeEq).trans eqn⟩

end Waterdrop.UpperHalfPlane
