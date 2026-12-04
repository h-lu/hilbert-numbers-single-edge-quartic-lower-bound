module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

/-! Leading determinant of a finite matrix with graded columns. Multiplication
by the inverse of the fixed right factor separates the powers before taking
the limit. The left factor need not be invertible. -/

@[expose] public noncomputable section
namespace Waterdrop.ScaledMoment
open Matrix Filter Set
open scoped Topology

def dilation (b : ℕ) (ξ : ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  diagonal (fun k => ξ^(k:ℕ))

theorem det_dilation (b : ℕ) (ξ : ℝ) : (dilation b ξ).det = ξ^(b*(b-1)/2) := by
  rw [dilation,det_diagonal,Finset.prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => i),
    Finset.sum_range_id]

/-- Each entry of the error is of order b, beyond every retained column.
The leading coefficient is the product of the two fixed determinants. -/
theorem det_limit {b : ℕ} (J G : Matrix (Fin b) (Fin b) ℝ) (hG : G.det ≠ 0)
    (M : ℝ → Matrix (Fin b) (Fin b) ℝ)
    (estimate : ∀ i a, ∃ C : ℝ, ∀ᶠ ξ in 𝓝[>] (0:ℝ),
      |(M ξ - J * dilation b ξ * G) i a| ≤ C*ξ^b) :
    Tendsto (fun ξ => (M ξ).det / ξ^(b*(b-1)/2)) (𝓝[>] 0) (𝓝 (J.det*G.det)) := by
  let E := fun ξ => M ξ - J * dilation b ξ * G
  let R : ℝ → Matrix (Fin b) (Fin b) ℝ := fun ξ i k =>
    ∑ a, (E ξ i a/ξ^(k:ℕ)) * G⁻¹ a k
  have positive : ∀ᶠ ξ : ℝ in 𝓝[>] 0, 0 < ξ := self_mem_nhdsWithin
  have entry (i a k : Fin b) : Tendsto (fun ξ => E ξ i a/ξ^(k:ℕ)) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨C,hC⟩ := estimate i a
    have power : (k:ℕ)+(b-k)=b := Nat.add_sub_of_le k.isLt.le
    have bound : ∀ᶠ ξ : ℝ in 𝓝[>] 0, ‖E ξ i a/ξ^(k:ℕ)‖ ≤ C*ξ^(b-k) := by
      filter_upwards [positive,hC] with ξ hp h
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp _),div_le_iff₀ (pow_pos hp _)]
      calc
        _ ≤ C * ξ^b := h
        _ = C * ξ^(b-k) * ξ^(k:ℕ) := by rw [mul_assoc,mul_comm (ξ^(b-k)),← pow_add,power]
    have hk : b-(k:ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt k.isLt
    have limit : Tendsto (fun ξ : ℝ => C*ξ^(b-k)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow hk] using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun ξ : ℝ => ξ) (𝓝[>] 0) (𝓝 0)).pow (b-k)).const_mul C
    exact squeeze_zero_norm' bound limit
  have hR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    simpa [R] using tendsto_finsetSum Finset.univ (fun a _ => (entry i a k).mul_const (G⁻¹ a k))
  have iden (ξ : ℝ) (hp : 0 < ξ) : M ξ = (J+R ξ) * dilation b ξ * G := by
    have recover : R ξ * dilation b ξ = E ξ * G⁻¹ := by
      ext i k
      rw [dilation,mul_diagonal,Matrix.mul_apply]
      simp only [R,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      field_simp [hp.ne']
    rw [add_mul,recover,add_mul,mul_assoc (E ξ),nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG),
      mul_one]
    simp only [E,add_sub_cancel]
  have matrixLimit : Tendsto (fun ξ => J+R ξ) (𝓝[>] 0) (𝓝 J) := by
    simpa using hR.const_add J
  have detLimit := (continuous_id.matrix_det.continuousAt (x := J)).tendsto.comp matrixLimit
  apply (detLimit.mul_const G.det).congr'
  filter_upwards [positive] with ξ hp
  change (J+R ξ).det*G.det = (M ξ).det/_
  rw [iden ξ hp,det_mul,det_mul,det_dilation,eq_div_iff (pow_ne_zero _ hp.ne')]
  ring

end Waterdrop.ScaledMoment
