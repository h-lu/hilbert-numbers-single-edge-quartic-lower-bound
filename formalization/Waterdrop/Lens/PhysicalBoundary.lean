module

public import Waterdrop.Lens.BoundaryReadout
public import Waterdrop.Lens.BottomGeometry

/-! Boundary comparison with the geometric bottom fixed by the rational
Hamiltonian. The base speed and the error on the bottom quotient are explicit
inputs to the extension. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.ChordExtension
open Polynomial Set Filter RealAxis ChordKernel Pencil PlanarDynamics
open scoped Polynomial Topology

theorem same_field_boundary_on_graph {ι : Type*} [Finite ι] {J : ℝ → ℝ} {p : ι → ℝ}
    {B : SignedBrackets J 0 (1/2) p} {order : ℕ} {δ : ℝ} {Vb Sb : ℚ[X][X]} {P : ℝ[X]}
    (chord : MatchedChord B order δ Vb Sb P) {m : ℕ} (hm : 2 ≤ m) (d : ℕ) {α : ℚ}
    (ha : 0 < α) (ha' : α < 1) (ν : ℕ) (hn : 0 < ν) :
    ∃ θ₀ > (0:ℝ), ∀ θ : ℚ, 0 < θ → (θ:ℝ) < θ₀ →
      let lens := Parameters.mk m d α θ
      let curve := bottomGraph m d α θ
      ∀ (a b S : Family),
        (∀ x ∈ Icc (-1:ℝ) 1, ∀ t ∈ bracketInputs B, 0 < atInput x 0 t S) →
        (let E := fun t => graphIntegral curve a b S t-edgeIntegral Vb Sb t
         ∃ e < B.margin/8, ∀ t ∈ bracketInputs B, DifferentiableAt ℝ E t ∧ max |E t| |deriv E t| ≤ e) →
        ∀ᶠ n : ℕ in atTop, 0 < n ∧
          let A := extend n ν lens.Δ a (C chord.profile)
          let speed := extend n ν lens.Δ S (chordSpeed chord.ξ chord.ℓ)
          (∀ x y t : ℝ, 0 < atInput x y t S → (Even ν ∨ 0 ≤ point x y lens.Δ) →
            0 < atInput x y t speed) ∧
          graphIntegral curve A b speed = graphIntegral curve a b S ∧
          let g := fun t => graphIntegral curve A b speed t-edgeIntegral (A.map onChord) (speed.map onChord) t
          ∃ e < B.margin/2, ∀ t ∈ bracketInputs B, DifferentiableAt ℝ g t ∧
            max |g t-J t| |deriv g t-deriv J t| ≤ e := by
  obtain ⟨U,hU,edge⟩ := same_field_boundary_of_bottom chord hm d ha ha' ν hn
  obtain ⟨T,hT,geom⟩ := graph_geometry hm d ha ha'
  refine ⟨min U T,lt_min hU hT,?_⟩
  intro θ positive small lens curve a b S
  have g := geom θ positive (small.trans_le (min_le_right ..))
  exact edge θ positive (small.trans_le (min_le_left ..)) curve a b S fun x hx => (g.1 x hx).2.2.2.2.1

end Waterdrop.Lens.ChordExtension
