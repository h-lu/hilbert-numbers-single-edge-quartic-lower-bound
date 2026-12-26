module

public import PlanarDynamics.SimpleZeroBrackets
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Restrict signed brackets around simple zeros to prescribed open intervals.
Both the endpoint signs and the slope use one positive margin after restriction. -/

@[expose] public noncomputable section
namespace Waterdrop
open PlanarDynamics Filter Set
open scoped Topology

def reindexBrackets {ι κ : Type*} {f : ℝ → ℝ} {a b : ℝ} {p : ι → ℝ}
    (B : SignedBrackets f a b p) (e : κ ↪ ι) : SignedBrackets f a b (p ∘ e) where
  left := B.left ∘ e
  right := B.right ∘ e
  sign := B.sign ∘ e
  margin := B.margin
  positive := B.positive
  orientation i := B.orientation (e i)
  endpoints i := B.endpoints (e i)
  disjoint i j h := B.disjoint (e i) (e j) (e.injective.ne h)
  left_bound i := B.left_bound (e i)
  right_bound i := B.right_bound (e i)
  slope_bound i := B.slope_bound (e i)

/-- The original slope inequality makes the oriented function strictly
increasing up to both new endpoints. Finiteness gives their common margin. -/
theorem localize_brackets {ι : Type*} [Finite ι] {f : ℝ → ℝ} {a b : ℝ} {p l r : ι → ℝ}
    (B : SignedBrackets f a b p) (zero : ∀ i, f (p i)=0) (inside : ∀ i, p i ∈ Ioo (l i) (r i)) :
    ∃ C : SignedBrackets f a b p, ∀ i, Icc (C.left i) (C.right i) ⊆ Ioo (l i) (r i) := by
  let u i := (max (B.left i) (l i) + p i)/2
  let v i := (p i + min (B.right i) (r i))/2
  have loc (i : ι) : (B.left i < u i ∧ l i < u i) ∧ u i < p i ∧ p i < v i ∧
      (v i < B.right i ∧ v i < r i) := by
    have ll := max_lt ((B.endpoints i).2.1) (inside i).1
    have rr := lt_min ((B.endpoints i).2.2.1) (inside i).2
    dsimp [u,v]
    constructor
    · exact ⟨by linarith [le_max_left (B.left i) (l i)],by linarith [le_max_right (B.left i) (l i)]⟩
    exact ⟨by linarith,by linarith,by linarith [min_le_left (B.right i) (r i)],
      by linarith [min_le_right (B.right i) (r i)]⟩
  have sub (i : ι) : Icc (u i) (v i) ⊆ Icc (B.left i) (B.right i) :=
    Icc_subset_Icc (loc i).1.1.le (loc i).2.2.2.1.le
  have signs (i : ι) : 0 < -(B.sign i * f (u i)) ∧ 0 < B.sign i * f (v i) := by
    let g := fun x => B.sign i * f x
    have slope (x : ℝ) (hx : x ∈ Icc (u i) (v i)) : 0 < B.sign i * deriv f x :=
      B.positive.trans_le (B.slope_bound _ _ (sub i hx))
    have diff (x : ℝ) (hx : x ∈ Icc (u i) (v i)) : DifferentiableAt ℝ f x :=
      differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul (slope x hx).ne')
    have strict : StrictMonoOn g (Icc (u i) (v i)) := strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x hx => (continuousAt_const.mul (diff x hx).continuousAt).continuousWithinAt)
      (fun x hx => by simpa [g,deriv_const_mul _ (diff x (interior_subset hx))] using slope x (interior_subset hx))
    have middle : p i ∈ Icc (u i) (v i) := ⟨(loc i).2.1.le,(loc i).2.2.1.le⟩
    have uv := middle.1.trans middle.2
    have lo := strict (left_mem_Icc.mpr uv) middle (loc i).2.1
    have hi := strict middle (right_mem_Icc.mpr uv) (loc i).2.2.1
    simpa [g,zero] using And.intro lo hi
  have eps (i : ι) : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < -(B.sign i*f (u i)) ∧ δ < B.sign i*f (v i) :=
    ((gt_mem_nhds (signs i).1).and (gt_mem_nhds (signs i).2)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0<δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,bound,each⟩ := (pos.and (((gt_mem_nhds B.positive).filter_mono nhdsWithin_le_nhds).and
    (eventually_all.mpr eps))).exists
  refine ⟨⟨u,v,B.sign,δ,hδ,B.orientation,fun i => ⟨(B.endpoints i).1.trans (loc i).1.1,
    (loc i).2.1,(loc i).2.2.1,(loc i).2.2.2.1.trans (B.endpoints i).2.2.2⟩,
    fun i j h => (B.disjoint i j h).mono (sub i) (sub j),fun i => (each i).1.le,fun i => (each i).2.le,
    fun i x hx => bound.le.trans (B.slope_bound _ _ (sub i hx))⟩,?_⟩
  exact fun i x hx => ⟨(loc i).1.2.trans_le hx.1,hx.2.trans_lt (loc i).2.2.2.2⟩

/-- Read the endpoint, orientation and uniform margin carried by the
pinned perturbation construction. -/
theorem bracket_half_margin {ι : Type*} {f g : ℝ→ℝ} {a b : ℝ} {e : ι→ℝ}
    (B : SignedBrackets f a b e)
    (err : ∀ i h, h∈Icc (B.left i) (B.right i) → |g h-f h|<B.margin/2 ∧ |deriv g h-deriv f h|<B.margin/2) :
    ∃ C : SignedBrackets g a b e, C.left=B.left ∧ C.right=B.right ∧ C.sign=B.sign ∧ C.margin=B.margin/2 :=
  ⟨B.perturb (g := g) (fun i h hh => (err i h hh).1) (fun i h hh => (err i h hh).2),rfl,rfl,rfl,rfl⟩

end Waterdrop
