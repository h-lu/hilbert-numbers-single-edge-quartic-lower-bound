module

public import Waterdrop.Pencil.Signs
public import Waterdrop.Pencil.Rescaling
public import Waterdrop.Algebra.InputDegree
public import Waterdrop.Algebra.SeparatedMoments

/-! Proposition 3.1 specialized to (2.2). Existence of the Hermite inverse
and reality of the marked values are proved for the actual platforms. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Finset Complex HermiteJet ResidueWeights
open scoped Polynomial

def fixedNode (n : ℕ) := SeparatedMoments.node n (fun i => nodeSign n (i+1))

def markedNodes (n : ℕ) : Finset ℕ := (range n).filter (fun i => i+1 ∈ Allocation.marked n)

/-- F is the pencil at input zero with the very same real nodes and complex
centers as in the root and sign calculations. -/
def fixedPoly (n s : ℕ) (η γ τ : ℝ) : ℂ[X] :=
  pencilPoly n s (platform n η) (fun i => (nodeSign n (i+1) : ℂ)) γ τ 0

theorem fixedNode_distinct (n : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    Set.InjOn (fixedNode n τ) (range n) ∧ ∀ i, fixedNode n τ i ≠ 0 := by
  have absNode (i : ℕ) : |fixedNode n τ i| = 4*τ^(n-i) := by
    simp only [fixedNode,SeparatedMoments.node,abs_mul,nodeSign,abs_pow,abs_of_pos hτ.1]
    split <;> norm_num
  have up : StrictMonoOn (fun i => |fixedNode n τ i|) (range n) := by
    intro i hi j hj hij
    change |fixedNode n τ i| < |fixedNode n τ j|
    rw [absNode,absNode]
    have hj' := mem_range.mp hj
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hτ.1 hτ.2 (by omega)) (by norm_num)
  refine ⟨fun i hi j hj he => up.injOn hi hj (congrArg abs he),?_⟩
  intro i he
  have x := absNode i
  rw [he,abs_zero] at x
  exact (ne_of_gt (mul_pos (by norm_num) (pow_pos hτ.1 (n-i)))) x.symm

theorem lift_nodal {ι : Type*} (J : Finset ι) (a : ι → ℝ) :
    lift (nodal J a) = nodal J (fun i => (a i : ℂ)) := by
  simp [ResidueWeights.lift,nodal,Polynomial.map_prod]

theorem fixedPoly_node (n s : ℕ) (η γ τ : ℝ) {i : ℕ} (hi : i < n) :
    (fixedPoly n s η γ τ).eval (fixedNode n τ i : ℂ) =
      (fixedNode n τ i : ℂ) * ((nodal (range n) (fixedNode n τ)).derivative.eval (fixedNode n τ i) : ℝ) *
        jump (platform n η) i := by
  let a := fixedNode n τ
  have formula : fixedPoly n s η γ τ =
      cleared (range n) (fun i => (a i : ℂ)) (jump (platform n η)) (platform n η 0) (tailPoly s γ) := by
    simp [fixedPoly,pencilPoly,a,fixedNode,SeparatedMoments.node]
  rw [formula,cleared_eval_node (range n) (fun h => (a h : ℂ)) (jump (platform n η)) _ _ (i := i) (mem_range.mpr hi),
    ← lift_nodal,eval_derivative_lift]

theorem fixedPoly_node_conditions (n s : ℕ) (η γ : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    (∀ i ∈ range n, (fixedPoly n s η γ τ).eval (fixedNode n τ i : ℂ) ≠ 0) ∧
    (∀ i ∈ markedNodes n, ((fixedPoly n s η γ τ).eval (fixedNode n τ i : ℂ)).im = 0) := by
  obtain ⟨hinj,hn⟩ := fixedNode_distinct n hτ
  constructor
  · intro i hi
    rw [fixedPoly_node n s η γ τ (mem_range.mp hi)]
    have dj : jump (platform n η) i ≠ 0 := by
      intro eq
      have e := congrArg re (sub_eq_zero.mp eq)
      exact ((center_mono n) (Nat.lt_succ_self i)).ne e.symm
    exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr (hn i))
      (ofReal_ne_zero.mpr (slope_ne_zero hinj hi))) dj
  · intro i hi
    obtain ⟨hin,mark⟩ := mem_filter.mp hi
    rw [fixedPoly_node n s η γ τ (mem_range.mp hin)]
    simp [jump,platform,height,mark,mul_im]

/-- For every 0<τ<1 the actual pencil admits one inverse for all numerators
and logarithmic corrections. The coefficient of the complete real polynomial
projection has exactly the asserted weights and moment-degree criterion. -/
theorem actual_projection (n s j : ℕ) (η γ : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    let a := fixedNode n τ
    let A := nodal (range n) a
    let B := A^(j+1)*nodal (markedNodes n) a
    let F := fixedPoly n s η γ τ
    ∃ G : ℂ[X], lift B ∣ F*G-1 ∧ ∀ (R : ℝ[X]) (c : ℝ),
      let weights := fun i => kappa (range n) (markedNodes n) a F (j+1) i * R.eval (a i) - c
      let V := RealAxis.projected A B R F G c (j+1)
      V.natDegree ≤ j+2 ∧ V.coeff (j+2) = NodeMoments.top (range n) a weights ∧ ∀ b : ℕ,
        (X^b * V.coeff (j+2)).degree < ((2*n : ℕ) : WithBot ℕ) ↔
          ∀ m < b, NodeMoments.moment (range n) a weights m = 0 := by
  dsimp only
  let a := fixedNode n τ
  let F := fixedPoly n s η γ τ
  have hm : markedNodes n ⊆ range n := filter_subset ..
  obtain ⟨hv,hr⟩ := fixedPoly_node_conditions n s η γ hτ
  have hd := (fixedNode_distinct n hτ).1
  have hc := (fixed_divisor hm hv (j+1)).1
  have lifted : lift ((nodal (range n) a)^(j+1)*nodal (markedNodes n) a) =
      (nodal (range n) (fun i => (a i : ℂ)))^(j+1) * nodal (markedNodes n) (fun i => (a i : ℂ)) := by
    rw [ResidueWeights.lift,Polynomial.map_mul,Polynomial.map_pow]
    rw [show Polynomial.map ofRealHom (nodal (range n) a) = _ from lift_nodal _ _,
      show Polynomial.map ofRealHom (nodal (markedNodes n) a) = _ from lift_nodal _ _]
  obtain ⟨G,inv⟩ := exists_inverse (lifted.symm ▸ hc)
  have hG := ReducedBlocks.inverse_dvd_iff.mpr inv
  refine ⟨G,hG,?_⟩
  intro R c
  refine ⟨RealAxis.input_degree _ _ _ _ _ _ _ (ReducedBlocks.highest_real hm hd _ _ R (j+1) hG hr),?_⟩
  rw [RealAxis.projected_coeff]
  refine ⟨Projection.highest_eq_top hm hd R F G c j hG hv hr,?_⟩
  intro b
  simpa only [card_range] using Projection.highest_degree_iff hm hd R F G c j b hG hv hr

end Waterdrop.Pencil
