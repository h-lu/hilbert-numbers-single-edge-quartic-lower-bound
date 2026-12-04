module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic

/-! Surjectivity of polynomial evaluation on finitely many distinct affine
points in all sufficiently large total degrees. The separating products
work over an arbitrary field and in any number of coordinates. -/

@[expose] public noncomputable section
namespace Waterdrop.AffineIntersection
open MvPolynomial Function Finset

abbrev Piece (σ k : Type*) [Field k] (n : ℕ) := ↥(restrictTotalDegree σ k n)

def sample {σ k ι : Type*} [Field k] (v : ι→σ→k) (n : ℕ) : Piece σ k n →ₗ[k] (ι→k) :=
  (LinearMap.pi (fun i => (aeval (v i)).toLinearMap)).comp (restrictTotalDegree σ k n).subtype

theorem sample_apply {σ k ι : Type*} [Field k] (v : ι→σ→k) (n : ℕ) (P : Piece σ k n) (i : ι) :
    sample v n P i=eval (v i) (P : MvPolynomial σ k) := rfl

private theorem separate {σ k : Type*} [Field k] {x y : σ→k} (ne : x≠y) :
    ∃ P : MvPolynomial σ k, eval x P=1 ∧ eval y P=0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  exact ⟨C ((x j-y j)⁻¹)*(X j-C (y j)),by simp [sub_ne_zero.mpr hj],by simp⟩

theorem surjective_sample {σ k ι : Type*} [Field k] [Fintype ι] {v : ι→σ→k} (inj : Injective v) :
    ∃ m : ℕ, ∀ n≥m, Surjective (sample v n) := by
  classical
  let factor (i j : ι) : MvPolynomial σ k := if h : i=j then 1 else (separate (inj.ne h)).choose
  have atSource (i j) : eval (v i) (factor i j)=1 := by
    by_cases h : i=j
    · simp [factor,h]
    · simpa [factor,h] using (separate (inj.ne h)).choose_spec.1
  have off {i j} (h : i≠j) : eval (v j) (factor i j)=0 := by
    simpa [factor,h] using (separate (inj.ne h)).choose_spec.2
  let delta (i) := ∏ j, factor i j
  have mark (i j) : eval (v j) (delta i)=if i=j then 1 else 0 := by
    rw [show delta i=∏ k, factor i k from rfl,map_prod]
    split_ifs with h
    · subst j
      simp [atSource]
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (off h)
  let m := univ.sup (fun i => (delta i).totalDegree)
  refine ⟨m,?_⟩
  intro n hn f
  have bound (i) : delta i∈restrictTotalDegree σ k n :=
    (mem_restrictTotalDegree _ _ _).2 ((Finset.le_sup (f:=fun j => (delta j).totalDegree) (mem_univ i)).trans hn)
  let b (i) : Piece σ k n := ⟨delta i,bound i⟩
  have read (i j) : sample v n (b i) j=if i=j then 1 else 0 := mark i j
  refine ⟨∑ i, f i • b i,?_⟩
  ext j
  simp [read,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

end Waterdrop.AffineIntersection
