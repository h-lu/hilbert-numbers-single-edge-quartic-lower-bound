module

public import Waterdrop.Lens.ChordGap
public import Waterdrop.Pencil.TwoEdgeComparison

/-! Boundary readout of one rational planar form and speed before the energy
substitution. The inputs still needed from the lens construction are its graph,
the base speed and the bottom trace approximation. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.ChordExtension
open Polynomial Set Filter MeasureTheory RealAxis ChordKernel Pencil PlanarDynamics
open scoped Polynomial Topology

def graphIntegral (curve : ℝ → ℝ) (a b S : Family) (t : ℝ) : ℝ :=
  ∫ x in (-1:ℝ)..1, (atInput x (curve x) t a + atInput x (curve x) t b * deriv curve x) /
    atInput x (curve x) t S

theorem graphIntegral_extend (curve : ℝ → ℝ) (n ν : ℕ) (hn : 0 < ν) (Δ : Plane)
    (bottom : ∀ x ∈ Icc (-1:ℝ) 1, point x (curve x) Δ = 0)
    (a b S : Family) (ξ ℓ : ℚ) (P : ℚ[X]) :
    graphIntegral curve (extend n ν Δ a (C P)) b (extend n ν Δ S (chordSpeed ξ ℓ)) =
      graphIntegral curve a b S := by
  funext t
  apply intervalIntegral.integral_congr
  intro x hx
  exact bottom_trace n ν hn Δ a b S ξ ℓ P x (curve x) t (deriv curve x)
    (bottom x (uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1) ▸ hx))

/-- At any matched row, the base bottom error and base positivity suffice to
read both edges in a single field, uniformly in the original input coordinate.
The gap hypothesis for the chord is discharged for the actual polynomial Δ.
The real boundary is integrated from left to right on the graph and from
right to left on the chord. -/
theorem same_field_boundary_of_bottom {ι : Type*} [Finite ι] {J : ℝ → ℝ} {p : ι → ℝ}
    {B : SignedBrackets J 0 (1/2) p} {order : ℕ} {δ : ℝ} {Vb Sb : ℚ[X][X]} {P : ℝ[X]}
    (chord : MatchedChord B order δ Vb Sb P) {m : ℕ} (hm : 2 ≤ m) (d : ℕ) {α : ℚ}
    (ha : 0 < α) (ha' : α < 1) (ν : ℕ) (hn : 0 < ν) :
    ∃ θ₀ > (0:ℝ), ∀ θ : ℚ, 0 < θ → (θ:ℝ) < θ₀ →
      let lens := Parameters.mk m d α θ
      ∀ (curve : ℝ → ℝ) (a b S : Family),
        (∀ x ∈ Icc (-1:ℝ) 1, point x (curve x) lens.Δ = 0) →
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
  obtain ⟨θ₀,hθ₀,gap⟩ := chord_gap_threshold hm d ha ha'
  refine ⟨θ₀,hθ₀,?_⟩
  intro θ hθ small lens curve a b S bottom positive err
  let K := chordSpeed chord.ξ chord.ℓ
  let base := graphIntegral curve a b S
  let model := fun t => edgeIntegral Vb Sb t-edgeIntegral (C chord.profile) K t
  let eb := fun t => base t-edgeIntegral Vb Sb t
  obtain ⟨e,he,be⟩ := err
  obtain ⟨z,hz,mz⟩ := chord.boundary
  obtain ⟨nonneg,pos,_,_⟩ := gap θ hθ small
  have μ : 0 < B.margin/8 := by linarith [B.positive]
  filter_upwards [chord_transfer lens ν a S chord.ξ chord.ℓ chord.profile (bracketInputs_compact B)
    positive nonneg pos μ] with n hn'
  obtain ⟨np,q,hq,cq⟩ := hn'
  let A := extend n ν lens.Δ a (C chord.profile)
  let speed := extend n ν lens.Δ S K
  let ec := fun t => edgeIntegral (A.map onChord) (speed.map onChord) t-edgeIntegral (C chord.profile) K t
  have unchanged := graphIntegral_extend curve n ν hn lens.Δ bottom a b S chord.ξ chord.ℓ chord.profile
  have iden : (fun t => graphIntegral curve A b speed t-edgeIntegral (A.map onChord) (speed.map onChord) t) =
      fun t => (model t+eb t)-ec t := by
    funext t
    rw [unchanged]
    dsimp [model,eb,ec,base]
    ring
  refine ⟨np,fun x y t => speed_positive n ν lens.Δ S chord.ξ chord.ℓ x y t,unchanged,
    z+e+q,by linarith,?_⟩
  intro t ht
  obtain ⟨dm,m₁,m₂⟩ := (and_congr_right fun _ => max_le_iff).mp (mz t ht)
  obtain ⟨db,b₁,b₂⟩ := (and_congr_right fun _ => max_le_iff).mp (be t ht)
  obtain ⟨dc,c₁,c₂⟩ := (and_congr_right fun _ => max_le_iff).mp (cq t ht)
  change DifferentiableAt ℝ model t at dm
  change DifferentiableAt ℝ eb t at db
  change DifferentiableAt ℝ ec t at dc
  have slope := (dm.hasDerivAt.fun_add db.hasDerivAt).fun_sub dc.hasDerivAt
  have compare (u v w j : ℝ) (hu : |u-j| ≤ z) (hv : |v| ≤ e) (hw : |w| ≤ q) :
      |u+v-w-j| ≤ z+e+q := by
    rw [show u+v-w-j = (u-j)+v-w by ring]
    exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hu hv)) hw)
  change DifferentiableAt ℝ (fun u => graphIntegral curve A b speed u-_) t ∧
    max |graphIntegral curve A b speed t-_-J t| |deriv (fun u => graphIntegral curve A b speed u-_) t-deriv J t| ≤ _
  rw [iden,show graphIntegral curve A b speed t-edgeIntegral (A.map onChord) (speed.map onChord) t =
    model t+eb t-ec t from congrFun iden t]
  refine ⟨(dm.add db).sub dc,max_le (compare _ _ _ _ m₁ b₁ c₁) ?_⟩
  rw [slope.deriv]
  exact compare _ _ _ _ m₂ b₂ c₂

end Waterdrop.Lens.ChordExtension
