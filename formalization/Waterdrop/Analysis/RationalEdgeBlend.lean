module

public import Waterdrop.Analysis.RationalEdge
public import Waterdrop.Analysis.WeightedEdge

/-! Reading a prescribed rational edge by adding the same large spatial weight
to the numerator and denominator. One integer works on the whole compact set. -/

@[expose] public noncomputable section
namespace Waterdrop.RealAxis
open Polynomial Set Filter MeasureTheory
open scoped Polynomial Topology

def spatialValue (w : ℚ[X]) (x : ℝ) : ℝ := (w.map (Rat.castHom ℝ)).eval x

theorem evalRat_C (w : ℚ[X]) (x t : ℝ) : evalRat (C w) x t = spatialValue w x := by
  simp [evalRat,readPoint,spatialValue]

def weightedSum (n : ℕ) (w : ℚ[X]) (a v : ℚ[X][X]) : ℚ[X][X] :=
  a + C (C (n:ℚ)*w)*v

theorem eval_weightedSum (n : ℕ) (w : ℚ[X]) (a v : ℚ[X][X]) (x t : ℝ) :
    evalRat (weightedSum n w a v) x t = evalRat a x t+n*spatialValue w x*evalRat v x t := by
  simp [weightedSum,evalRat,readPoint,spatialValue]

/-- Positive base speed on the compact chord and positivity of the gap in the
interior suffice. The limiting quotient has a globally positive denominator. -/
theorem weighted_edge_C1 {T : Set ℝ} (hT : IsCompact T) (a S v K : ℚ[X][X])
    (hS : ∀ x ∈ Icc (-1:ℝ) 1, ∀ t ∈ T, 0 < evalRat S x t)
    (hK : ∀ x t : ℝ, 0 < evalRat K x t)
    (w : ℚ[X]) (hn : ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ spatialValue w x)
    (hp : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < spatialValue w x) :
    let E := fun n t => edgeIntegral (weightedSum n w a v) (weightedSum n w S K) t - edgeIntegral v K t
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n t, t ∈ T →
      DifferentiableAt ℝ (E n) t ∧ max |E n t| |deriv (E n) t| ≤ e n := by
  let val := fun (p : ℚ[X][X]) (z : ℝ × ℝ) => evalRat p z.1 z.2
  let V := fun z => val v z / val K z
  let A := fun z => (val a z - V z*val S z)/val K z
  let B := fun z => val S z/val K z
  have sm (p : ℚ[X][X]) : ContDiff ℝ 1 (val p) := evalRat_contDiff p 1
  have reg (z : ℝ × ℝ) : val K z ≠ 0 := (hK ..).ne'
  have smoothV : ContDiff ℝ 1 V := (sm v).div (sm K) reg
  have smoothA : ContDiff ℝ 1 A := ((sm a).sub (smoothV.mul (sm S))).div (sm K) reg
  have smoothB : ContDiff ℝ 1 B := (sm S).div (sm K) reg
  have order : (-1:ℝ) ≤ 1 := by norm_num
  obtain ⟨e,lim,uniform⟩ := WeightedEdge.integral_C1_limit order hT A B smoothA smoothB
    (fun x hx t ht => div_pos (hS x hx t ht) (hK x t)) (spatialValue w) (Polynomial.continuous _) hn hp
  obtain ⟨X,U,_,ho,hX,hU,positive⟩ := generalized_tube_lemma (s := Icc (-1:ℝ) 1) isCompact_Icc hT
    (isOpen_lt continuous_const (sm S).continuous : IsOpen {z | 0 < val S z})
    (fun z hz => hS _ hz.1 _ hz.2)
  let F := fun (n : ℕ) (t : ℝ) => ∫ x in (-1:ℝ)..1, A (x,t)/(B (x,t)+n*spatialValue w x)
  have eqn (n : ℕ) (t : ℝ) (ht : t ∈ U) :
      edgeIntegral (weightedSum n w a v) (weightedSum n w S K) t - edgeIntegral v K t = F n t := by
    have cont (p : ℚ[X][X]) : Continuous (fun x => evalRat p x t) :=
      (sm p).continuous.comp (continuous_id.prodMk continuous_const)
    have den (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : 0 < evalRat (weightedSum n w S K) x t := by
      rw [eval_weightedSum]
      exact add_pos_of_pos_of_nonneg (positive (mk_mem_prod (hX hx) ht))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hn x hx)) (hK x t).le)
    have hc := (cont (weightedSum n w a v)).continuousOn.div (cont (weightedSum n w S K)).continuousOn
      (fun x hx => (den x hx).ne')
    have hc' := (cont v).div (cont K) (fun x => (hK x t).ne')
    rw [edgeIntegral,edgeIntegral,← intervalIntegral.integral_sub
      (f := fun x => evalRat (weightedSum n w a v) x t/evalRat (weightedSum n w S K) x t)
      (g := fun x => evalRat v x t/evalRat K x t) (hc.intervalIntegrable_of_Icc order) (hc'.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc (-1:ℝ) 1 := uIcc_of_le order ▸ hx
    have nz := (den x hx').ne'
    rw [eval_weightedSum] at nz
    have scaled : evalRat S x t/evalRat K x t+n*spatialValue w x ≠ 0 := by
      rw [div_add' _ _ _ (hK x t).ne']
      exact div_ne_zero nz (hK x t).ne'
    dsimp only [A,B,V,val]
    rw [eval_weightedSum,eval_weightedSum]
    field_simp [nz,scaled,(hK x t).ne']
    ring
  refine ⟨e,lim,?_⟩
  intro n t ht
  have germ : (fun u => edgeIntegral (weightedSum n w a v) (weightedSum n w S K) u-edgeIntegral v K u)
      =ᶠ[𝓝 t] F n := eventually_of_mem (ho.mem_nhds (hU ht)) fun u hu => eqn n u hu
  obtain ⟨df,bound⟩ := uniform n t ht
  dsimp only
  rw [germ.eq_of_nhds,germ.deriv_eq]
  exact ⟨germ.differentiableAt_iff.mpr df,bound⟩

end Waterdrop.RealAxis
