module

public import Waterdrop.Lens.BottomGeometry
public import Waterdrop.Analysis.PlaneCurvature
public import Waterdrop.Dynamics.Field

@[expose] public section

/-! A single strict-concavity certificate on a fixed physical rectangle,
valid for the rational waterdrop deformation and every nonnegative energy. -/

noncomputable section
namespace Waterdrop.Lens
open Set Filter Polynomial PlaneCurvature ChordExtension
open scoped Topology Polynomial

def gapPerturbation (m d : ℕ) (α : ℚ) : QPoly :=
  let p := Parameters.mk m d α 0
  MvPolynomial.C p.β⁻¹*(p.Y^d-p.line (m*d))

theorem gap_affine (m d : ℕ) (α θ : ℚ) :
    (Parameters.mk m d α θ).Δ=(Parameters.mk m d α 0).Δ+
      MvPolynomial.C θ*gapPerturbation m d α := by
  dsimp only [Parameters.Δ,gapPerturbation,Parameters.β,Parameters.Y,Parameters.line,Parameters.z]
  simp only [map_zero,zero_mul,add_zero]
  ring

theorem gap_coordinates {m : ℕ} (hm : 2 ≤ m) (d : ℕ) {α : ℚ} (ha : 0<α) (θ : ℚ)
    (z : Space) : point (z 0) (z 1) (Parameters.mk m d α θ).Δ =
      gap (baseGraph m α) (toReal (gapPerturbation m d α)) θ z := by
  let p := Parameters.mk m d α 0
  have base : point (z 0) (z 1) p.Δ=z 1-(baseGraph m α).eval (z 0) := by
    rw [(eval_coordinates ..).2.1,(eval_coordinates ..).1]
    simp only [p,Rat.cast_zero,zero_mul,add_zero,baseGraph,eval_mul,eval_C,eval_sub,eval_pow]
    field_simp [(scaleY_pos hm ha).ne']
    ring
  have vec : ![z 0,z 1]=z := by funext i; fin_cases i <;> rfl
  rw [gap_affine,map_add,map_mul,base]
  simp [gap,point,toReal,MvPolynomial.eval_map,vec]
  exact Or.inl rfl

theorem base_le_graph {m d : ℕ} {α θ : ℚ} (hm : 2 ≤ m) (ha : 0<α) (x : ℝ)
    (hy : ((coordZ α).eval x)^m ≤
      point x (bottomGraph m d α θ x) (Parameters.mk m d α θ).Y) :
    (baseGraph m α).eval x ≤ bottomGraph m d α θ x := by
  rw [(eval_coordinates ..).1] at hy
  simp only [baseGraph,eval_mul,eval_C,eval_sub,eval_pow]
  rw [inv_mul_le_iff₀ (scaleY_pos hm ha)]
  linarith

def lensBox (b : ℝ) : Set Space := Icc ![-1,b] ![1,0]

theorem mem_lensBox {b : ℝ} {z : Space} : z∈lensBox b ↔ z 0∈Icc (-1:ℝ) 1 ∧ b≤z 1 ∧ z 1≤0 := by
  constructor
  · intro h
    exact ⟨⟨h.1 0,h.2 0⟩,h.1 1,h.2 1⟩
  · rintro ⟨h,lo,hi⟩
    constructor <;> intro i <;> fin_cases i
    · exact h.1
    · exact lo
    · exact h.2
    · exact hi

/-- The ordinate cutoff comes from the minimum of the undeformed graph.
D.1 puts every deformed bottom above this same cutoff. -/
theorem gap_box_threshold {m : ℕ} (hm : 2 ≤ m) (d : ℕ) {α : ℚ} (ha : 0<α) (cap : α<1) :
    ∃ b k : ℝ, 0<k ∧ (∀ x∈Icc (-1:ℝ) 1, b≤(baseGraph m α).eval x) ∧
      ∃ T>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<T →
        StrictConcaveOn ℝ (lensBox b) (tilted (baseGraph m α) (toReal (gapPerturbation m d α)) k θ) ∧
        ∀ z∈lensBox b, NegativeCurvature (tilted (baseGraph m α) (toReal (gapPerturbation m d α)) k θ) z := by
  let g := baseGraph m α
  obtain ⟨x,_,low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num : (-1:ℝ)≤1))
    g.continuous.continuousOn
  have curv (z : Space) (hz : z∈lensBox (g.eval x)) : 0<g.derivative.derivative.eval (z 0) := by
    rw [show g=baseGraph m α by rfl,baseGraph_curvature hm ha]
    have ap : (α:ℝ)<1 := by exact_mod_cast cap
    exact mul_pos (by norm_num) (pow_pos ((sub_pos.mpr ap).trans_le (coord_mem ha (mem_lensBox.mp hz).1).1) _)
  obtain ⟨k,hk,small⟩ := tilted_strictConcave (K := lensBox (g.eval x)) isCompact_Icc (convex_Icc ..)
    g (toReal (gapPerturbation m d α)) curv
  obtain ⟨T,tp,win⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (small.filter_mono nhdsWithin_le_nhds)
  exact ⟨g.eval x,k,hk,fun _ hx => low hx,T,tp,fun θ ht hθ => win ⟨by exact_mod_cast ht,hθ⟩⟩

end Waterdrop.Lens
