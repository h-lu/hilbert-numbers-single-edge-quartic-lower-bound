module

public import PlanarDynamics.SimpleZeroBrackets
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Assembly of signed brackets on ordered real windows, and transport
of C¹ regularity back to the original affine input coordinate. -/

@[expose] public noncomputable section
namespace Waterdrop
open Filter Set PlanarDynamics
open scoped Topology

theorem contDiffOn_of_affine_rescaling {f : ℝ → ℝ} {a b c l r : ℝ} (hb : 0<b) (hc : c≠0)
    (h : ∀ u ∈ Ioo l r, ContDiffAt ℝ 1 (fun x => f (a+b*x)/c) u) :
    ContDiffOn ℝ 1 f (Ioo (a+b*l) (a+b*r)) := by
  intro y hy
  let ψ := fun z : ℝ => (z-a)/b
  have smooth : ContDiff ℝ 1 ψ := (contDiff_id.sub contDiff_const).div_const _
  have loc : ψ y ∈ Ioo l r := ⟨(lt_div_iff₀ hb).mpr (by linarith [hy.1]),
    (div_lt_iff₀ hb).mpr (by linarith [hy.2])⟩
  have inv (z : ℝ) : a+b*ψ z=z := by dsimp [ψ]; field_simp; ring
  have e : f = fun z => (f (a+b*ψ z)/c)*c := by
    funext z; rw [inv,div_mul_cancel₀ _ hc]
  exact ((h _ loc).comp (f := ψ) y smooth.contDiffAt |>.mul contDiffAt_const).contDiffWithinAt.congr
    (fun x _ => congrFun e x) (congrFun e y)

/-- Ordered local windows give disjoint ambient brackets with a single
positive endpoint and derivative margin, including differing label types. -/
theorem combine_window_brackets {N : ℕ} {ι : Fin N → Type*} {f : ℝ → ℝ} {a b : ℝ}
    {l r : Fin N → ℝ} {p : (j : Fin N) → ι j → ℝ}
    (inside : ∀ j, a≤l j ∧ r j≤b) (ordered : ∀ i j, i<j → r i<l j)
    (B : ∀ j, SignedBrackets f (l j) (r j) (p j)) :
    Nonempty (SignedBrackets f a b (fun x : (j : Fin N) × ι j => p x.1 x.2)) := by
  have small (j : Fin N) : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ<(B j).margin :=
    (gt_mem_nhds (B j).positive).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0<μ := self_mem_nhdsWithin
  obtain ⟨μ,hμ,bound⟩ := (pos.and (eventually_all.mpr small)).exists
  refine ⟨⟨fun x => (B x.1).left x.2,fun x => (B x.1).right x.2,fun x => (B x.1).sign x.2,
    μ,hμ,fun x => (B x.1).orientation x.2,?_,?_,fun x => (bound _).le.trans ((B x.1).left_bound x.2),
    fun x => (bound _).le.trans ((B x.1).right_bound x.2),
    fun i x hx => (bound _).le.trans ((B i.1).slope_bound i.2 x hx)⟩⟩
  · rintro ⟨i,x⟩
    obtain ⟨l₀,l₁,r₀,r₁⟩ := (B i).endpoints x
    exact ⟨(inside i).1.trans_lt l₀,l₁,r₀,r₁.trans_le (inside i).2⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ ne
    have sep {i j : Fin N} (lt : i<j) (x : ι i) (y : ι j) :
        Disjoint (Icc ((B i).left x) ((B i).right x)) (Icc ((B j).left y) ((B j).right y)) := by
      have h := ((B i).endpoints x).2.2.2.trans ((ordered i j lt).trans ((B j).endpoints y).1)
      exact Set.disjoint_left.mpr (fun _ hx hy => h.not_ge (hy.1.trans hx.2))
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact sep lt x y
    · exact (B i).disjoint x y (fun eq => ne (congrArg (Sigma.mk i) eq))
    · exact (sep gt y x).symm

end Waterdrop
