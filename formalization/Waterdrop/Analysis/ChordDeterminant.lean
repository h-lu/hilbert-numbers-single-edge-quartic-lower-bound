module

public import Waterdrop.Analysis.ChordJet
public import Waterdrop.Analysis.ChordMatching
public import Waterdrop.Analysis.MonomialGram
public import Waterdrop.Analysis.ScaledMomentDeterminant

/-! Nonsingularity at every sufficiently small positive spatial scale for the
actual interval moments of the translated straight-edge kernel. -/

@[expose] public noncomputable section
namespace Waterdrop.ChordKernel
open Matrix Filter MeasureTheory Set Polynomial
open scoped Topology Polynomial

def jetMatrix (b : ℕ) : Matrix (Fin b) (Fin b) ℝ := fun j k => jetEntry j k

private theorem moment_remainder {b : ℕ} (hb : 0 < b) (j a : Fin b) {ξ : ℝ} (hp : 0 < ξ) :
    |(momentMatrix b ξ - jetMatrix b * ScaledMoment.dilation b ξ * MonomialGram.matrix b (-1) 1) j a| ≤
      (2 * (((j:ℕ)+b).choose b:ℝ))*ξ^b := by
  let f := fun (k : Fin b) (x : ℝ) => (jetEntry j k*ξ^(k:ℕ))*(x^(k:ℕ)*x^(a:ℕ))
  let poly := fun x : ℝ => ∑ k : Fin b, jetEntry j k*(ξ*x)^(k:ℕ)
  have hi (k : Fin b) : Continuous (f k) := by dsimp [f]; fun_prop
  have expanded (x : ℝ) : x^(a:ℕ)*poly x = ∑ k : Fin b, f k x := by
    simp only [poly,Finset.mul_sum,f,mul_pow]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have integralPoly : (∫ x in (-1:ℝ)..1, x^(a:ℕ)*poly x) =
      (jetMatrix b * ScaledMoment.dilation b ξ * MonomialGram.matrix b (-1) 1) j a := by
    simp_rw [expanded]
    rw [intervalIntegral.integral_finsetSum (fun k _ => (hi k).intervalIntegrable _ _),
      Matrix.mul_apply]
    simp only [f,intervalIntegral.integral_const_mul,ScaledMoment.dilation,mul_diagonal,
      MonomialGram.matrix,jetMatrix]
  have hi₁ : Continuous (fun x : ℝ => x^(a:ℕ)*coefficient j (ξ*x)) :=
    (continuous_id.pow _).mul ((coefficient_contDiff j 0).continuous.comp (continuous_const.mul continuous_id))
  have hi₂ : Continuous (fun x : ℝ => x^(a:ℕ)*poly x) :=
    (continuous_finsetSum _ (fun k _ => hi k)).congr (fun x => (expanded x).symm)
  rw [Matrix.sub_apply,momentMatrix,← integralPoly,
    ← intervalIntegral.integral_sub (hi₁.intervalIntegrable _ _) (hi₂.intervalIntegrable _ _)]
  have bound (x : ℝ) (hx : x ∈ uIoc (-1:ℝ) 1) :
      ‖x^(a:ℕ)*coefficient j (ξ*x)-x^(a:ℕ)*poly x‖ ≤ (((j:ℕ)+b).choose b:ℝ)*ξ^b := by
    have inside : x ∈ Icc (-1:ℝ) 1 :=
      uIcc_of_le (by norm_num : (-1:ℝ)≤1) ▸ uIoc_subset_uIcc hx
    have small : |x| ≤ 1 := abs_le.mpr inside
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_pow]
    calc
      _ ≤ |coefficient j (ξ*x) - poly x| :=
        mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) small)
      _ ≤ (((j:ℕ)+b).choose b:ℝ)*|ξ*x|^b := coefficient_remainder hb j (ξ*x)
      _ ≤ _ := by
        gcongr
        rw [abs_mul,abs_of_pos hp]
        exact mul_le_of_le_one_right hp.le small
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1:ℝ)) (b := 1) bound
  norm_num [Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

/-- The first nonzero asymptotic coefficient in Appendix C, with its precise
exponent and the two actual real determinants. -/
theorem momentMatrix_det_limit (b : ℕ) :
    Tendsto (fun ξ => (momentMatrix b ξ).det / ξ^(b*(b-1)/2)) (𝓝[>] 0)
      (𝓝 ((jetMatrix b).det * (MonomialGram.matrix b (-1) 1).det)) := by
  apply ScaledMoment.det_limit _ _ (MonomialGram.posDef b (by norm_num : (-1:ℝ)<1)).det_pos.ne'
  intro j a
  refine ⟨2 * (((j:ℕ)+b).choose b:ℝ),?_⟩
  filter_upwards [show ∀ᶠ ξ : ℝ in 𝓝[>] 0, 0 < ξ from self_mem_nhdsWithin] with ξ hp
  exact moment_remainder (Nat.zero_lt_of_lt j.isLt) j a hp

theorem momentMatrix_det_eventually_pos (b : ℕ) :
    ∀ᶠ ξ : ℝ in 𝓝[>] 0, 0 < (momentMatrix b ξ).det := by
  have limitPos := mul_pos (jetMatrix_posDef b).det_pos
    (MonomialGram.posDef b (by norm_num : (-1:ℝ)<1)).det_pos
  filter_upwards [(momentMatrix_det_limit b).eventually (lt_mem_nhds limitPos),
    (self_mem_nhdsWithin : ∀ᶠ ξ : ℝ in 𝓝[>] 0, 0 < ξ)] with ξ h hp
  exact (div_pos_iff_of_pos_right (pow_pos hp _)).mp h

/-- One arbitrarily small positive rational scale can be used for every size
in a prescribed finite set, and hence for every target of any of these sizes. -/
theorem common_rational_shift (sizes : Finset ℕ) {δ : ℝ} (hp : 0 < δ) :
    ∃ ξ : ℚ, 0 < ξ ∧ (ξ:ℝ) < δ ∧ ∀ b ∈ sizes, 0 < (momentMatrix b ξ).det := by
  have all : ∀ᶠ ξ : ℝ in 𝓝[>] 0, ∀ b ∈ sizes, 0 < (momentMatrix b ξ).det :=
    (Filter.eventually_all_finset _).mpr fun b _ => momentMatrix_det_eventually_pos b
  obtain ⟨r,hr,inside⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp all
  obtain ⟨q,hq,lt⟩ := exists_rat_btwn (lt_min hp hr)
  exact ⟨q,by exact_mod_cast hq,(lt_min_iff.mp lt).1,inside ⟨hq,(lt_min_iff.mp lt).2⟩⟩

end Waterdrop.ChordKernel
