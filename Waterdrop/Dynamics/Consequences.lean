module

public import Waterdrop.Statement

@[expose] public section

/-! The two counting corollaries on p. 1. Suprema take values in the
extended nonnegative reals, allowing an unbounded set of finite witnesses. -/

noncomputable section
namespace Waterdrop
open Set Filter Hilbert16Target PlanarDynamics
open scoped Topology ENNReal

def nestNumberThree (D : ℕ) : ℝ≥0∞ :=
  sSup {x | ∃ (k : ℕ) (X : PolynomialVectorField) (q : Plane) (O : Fin k → Set Plane),
    x = (k : ℝ≥0∞) ∧ FieldDegree X ≤ D ∧ (equilibria X).Finite ∧ (equilibria X).ncard = 3 ∧
    Function.Injective O ∧ OneNest q O ∧ ∀ i, HyperbolicLimitCycle X (O i)}

def hilbertNumber (D : ℕ) : ℝ≥0∞ :=
  sSup {x | ∃ (k : ℕ) (X : PolynomialVectorField) (O : Fin k → Set Plane),
    x = (k : ℝ≥0∞) ∧ FieldDegree X ≤ D ∧ Function.Injective O ∧
    ∀ i, PeriodicOrbit X (O i) ∧ IsolatedOrbit X (O i)}

theorem Realization.rational_witness {D : ℕ} {r : Region} (h : Realization D r) :
    ∃ (X : Fin 2 → QPoly) (O : Fin (Allocation.guarantee D r) → Set Plane),
      FieldDegree (fun i => toReal (X i)) = D ∧ NestAt r D (fun i => toReal (X i)) O := by
  obtain ⟨A,_,_,_,_,e,_,O,he,_,_,hall⟩ := h
  obtain ⟨t,ht,hsmall⟩ := exists_rat_btwn he
  exact ⟨fun i => A.drift i + MvPolynomial.C t * A.perturbation i,O t,
    A.rational_specialization t ▸ hall (t:ℝ) ⟨ht,hsmall⟩⟩

theorem Realization.le_nestNumberThree {D : ℕ} (h : Realization D .plane) :
    (Allocation.guarantee D .plane : ℝ≥0∞) ≤ nestNumberThree D := by
  obtain ⟨X,O,deg,inj,orb,q,a,b,_,hqa,hqb,hab,_,_,nest,_,eq⟩ := h.rational_witness
  apply le_sSup
  refine ⟨_,_,q,O,rfl,deg.le,?_,?_,inj,nest,fun i => (orb i).limitCycle⟩
  · rw [show equilibria _ = {q,a,b} from eq]
    exact toFinite _
  · rw [show equilibria _ = {q,a,b} from eq]
    simp [hqa,hqb,hab]

theorem Realization.le_hilbertNumber {D : ℕ} {r : Region} (h : Realization D r) :
    (Allocation.guarantee D r : ℝ≥0∞) ≤ hilbertNumber D := by
  obtain ⟨X,O,deg,inj,orb,_⟩ := h.rational_witness
  apply le_sSup
  refine ⟨_,_,O,rfl,deg.le,inj,?_⟩
  intro i
  obtain ⟨isol,γ,T,ode,eq,_⟩ := (orb i).limitCycle
  exact ⟨⟨γ,T,ode,eq⟩,isol⟩

theorem QuarticGrowth.normalized {r : Region} (h : QuarticGrowth r) :
    Tendsto (fun D : ℕ => (Allocation.guarantee D r : ℝ)/(D:ℝ)^4)
      atTop (𝓝 Allocation.leadingCoefficient) := by
  obtain ⟨K,D₀,_,bound⟩ := h
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_const_div_atTop_nhds_zero_nat K).eventually (gt_mem_nhds hδ))
  refine ⟨max 1 (max D₀ N),?_⟩
  intro D hD
  obtain ⟨hd,h₀,hn⟩ : 1 ≤ D ∧ D₀ ≤ D ∧ N ≤ D := by simpa only [max_le_iff] using hD
  have pos : 0 < (D:ℝ) := by exact_mod_cast hd
  rw [Real.dist_eq,div_sub' (pow_ne_zero 4 pos.ne'), mul_comm ((D:ℝ)^4) Allocation.leadingCoefficient,abs_div,abs_of_pos (pow_pos pos 4)]
  calc
    _ ≤ (K*(D:ℝ)^3)/(D:ℝ)^4 := by gcongr; exact bound D h₀
    _ = K/(D:ℝ) := by field_simp
    _ < δ := hN D hn

/-- Liminf for the supremum over all nests in fields with exactly three
real equilibria, and both pointwise unrestricted Hilbert lower bounds. -/
theorem counting_corollaries (h : MainStatement) :
    ENNReal.ofReal Allocation.leadingCoefficient ≤
      liminf (fun D : ℕ => nestNumberThree D / (D : ℝ≥0∞)^4) atTop ∧
    ∀ D ≥ 12, ∀ r, (Allocation.guarantee D r : ℝ≥0∞) ≤ hilbertNumber D := by
  have c := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (uniformQuarticGrowth_iff.mp h.2 .plane).normalized
  refine ⟨?_,fun D hD r => (h.1 D hD r).le_hilbertNumber⟩
  rw [← c.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 12] with D hD
  have pos : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_div_of_pos (pow_pos pos 4),ENNReal.ofReal_pow pos.le,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  change (Allocation.guarantee D .plane : ℝ≥0∞)*_⁻¹ ≤ nestNumberThree D*_⁻¹
  exact mul_le_mul_left (h.1 D hD .plane).le_nestNumberThree _

end Waterdrop
