module

public import Waterdrop.Pencil.WindowPeriod

/-! The rational real-axis pullback on the proposed bottom edge.
The denominator is uniformly positive on compact sets of bracket inputs. -/

@[expose] public noncomputable section
namespace Waterdrop
open Polynomial Lagrange Complex Set ResidueWeights
open scoped Polynomial

namespace RealAxis

def scaleSpace {K : Type*} [CommRing K] (M : K) (p : K[X][X]) := p.map (compRingHom (C M*X))

theorem evalRat_scaleSpace (M : ℚ) (p : ℚ[X][X]) (x t : ℝ) :
    evalRat (scaleSpace M p) x t = evalRat p (M*x) t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [scaleSpace,evalRat,Polynomial.map_add,map_add] using congrArg₂ (·+·) hp hq
  | monomial i a => simp [evalRat,readPoint,scaleSpace,coe_compRingHom_apply,map_comp,eval_comp]

theorem read_scaleSpace {K : Type*} [CommRing K] (M : K) (p : K[X][X]) (x t : K) :
    readPoint x t (scaleSpace M p) = readPoint (M*x) t p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [scaleSpace,Polynomial.map_add,map_add] using congrArg₂ (·+·) hp hq
  | monomial i a => simp [readPoint,scaleSpace,coe_compRingHom_apply]

/-- A nonzero real change of spatial scale and its Jacobian preserve the
exact spatial degree of every input coefficient, including zero blocks. -/
theorem scaled_coefficient_degree {V : ℝ[X][X]} {Vb : ℚ[X][X]} {M : ℝ} (hM : M≠0)
    (pullback : ∀ x t : ℝ, evalRat Vb x t = M*readPoint (M*x) t V) (i : ℕ) :
    (Vb.coeff i).degree = (V.coeff i).degree := by
  let ρ := Rat.castHom ℝ
  have full : Vb.map (mapRingHom ρ) = C (C M)*scaleSpace M V := by
    apply ext_on_plane
    intro x t
    rw [map_mul,read_constant,eval_C,read_scaleSpace]
    exact pullback x t
  have eqn := congrArg (fun q : ℝ[X][X] => q.coeff i) full
  simp only [coeff_map,coe_mapRingHom,scaleSpace,coeff_C_mul,coe_compRingHom_apply] at eqn
  have one : (C M*X).degree = 1 := degree_C_mul_X hM
  rw [← degree_map_eq_of_injective ρ.injective (Vb.coeff i),eqn,degree_C_mul hM,
    degree_comp (one ▸ (by decide : (0:WithBot ℕ)<1)),one,mul_one]

theorem continuous_readPoint (p : ℝ[X][X]) : Continuous (fun z : ℝ × ℝ => readPoint z.1 z.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact continuous_add.comp (hp.prodMk hq)
  | monomial i a =>
    simp [readPoint]
    fun_prop

/-- A single strictly positive speed bound across the spatial edge and all selected inputs. -/
def positiveOnEdge (S : ℚ[X][X]) (T : Set ℝ) : Prop :=
  ∃ δ > (0:ℝ), ∀ x ∈ Icc (-1:ℝ) 1, ∀ t ∈ T, δ ≤ evalRat S x t

end RealAxis

namespace Pencil

def bottomNumerator (n s L : ℕ) (η γ τ c : ℝ) (R : ℝ[X]) (G : ℂ[X]) : ℝ[X][X] :=
  RealAxis.projected (nodal (Finset.range n) (fixedNode n τ)) (fixedDivisor n L τ)
    R (fixedPoly n s η γ τ) G c L

/-- For every integer cutoff the physical-coordinate polynomials are rational and
evaluate to M V(Mx,t) and the squared modulus of the actual moving pencil. -/
theorem rational_bottom_edge (n s L : ℕ) (η γ τ c : ℚ) (R : ℚ[X])
    (G : CoefficientFields.gaussianRationals[X]) (M : ℕ) :
    ∃ Vb Sb : ℚ[X][X], (∀ x t : ℝ, RealAxis.evalRat Vb x t =
      M * RealAxis.readPoint (M*x) t (bottomNumerator n s L η γ τ c
        (R.map (Rat.castHom ℝ)) (G.map CoefficientFields.gaussianRationals.subtype))) ∧
      (∀ x t : ℝ, RealAxis.evalRat Sb x t = normSq ((pencilAt n s η γ τ t).eval ((M*x : ℝ) : ℂ))) := by
  obtain ⟨V,S,hV,hS⟩ := rational_projection n s L η γ τ c R G
  refine ⟨C (C (M:ℚ))*RealAxis.scaleSpace (M:ℚ) V,RealAxis.scaleSpace (M:ℚ) S,?_,?_⟩
  · intro x t
    unfold RealAxis.evalRat
    rw [Polynomial.map_mul,map_mul]
    change _ * RealAxis.evalRat (RealAxis.scaleSpace (M:ℚ) V) x t = _
    rw [RealAxis.evalRat_scaleSpace,RealAxis.evalRat,hV]
    simp [bottomNumerator]
  · intro x t
    rw [RealAxis.evalRat_scaleSpace,RealAxis.evalRat,hS,RealAxis.read_speed,pencilAt_eq_linear,
      eval_sub,eval_mul,eval_C]
    have A : nodePolynomial n τ = lift (nodal (Finset.range n) (fixedNode n τ)) := (lift_nodal ..).symm
    simp only [A,eval_lift,Rat.cast_natCast]

theorem WindowRoots.nonreal_on_window {n s : ℕ} {η γ τ U : ℝ} {K : ℚ}
    (roots : WindowRoots n s η γ τ U K) {j : ℕ} (hj : j≤n) {u : ℝ} (hu : |u|≤U)
    (ht : windowInput n j η u ∈ Icc 0 (1/2:ℝ)) (x : ℝ) :
    (pencilAt n s η γ τ (windowInput n j η u)).eval (x:ℂ) ≠ 0 := by
  intro hit
  rcases (roots.root_location hj hu ht x hit).2 with upper|lower
  · exact (lt_irrefl (0:ℝ)) upper.1.1
  · exact (lt_irrefl (0:ℝ)) lower

/-- Compactness gives a common lower bound even when T is a union of closed
intervals. The hypotheses refer to the location of actual pencil roots. -/
theorem bottom_speed_lower_bound {n s : ℕ} {η γ τ : ℝ} (M : ℕ) {T : Set ℝ} (compact : IsCompact T)
    (away : ∀ t ∈ T, ∀ x : ℝ, (pencilAt n s η γ τ t).eval (x:ℂ) ≠ 0)
    {Sb : ℚ[X][X]} (speed : ∀ x t : ℝ, RealAxis.evalRat Sb x t =
      normSq ((pencilAt n s η γ τ t).eval ((M*x : ℝ) : ℂ))) :
    RealAxis.positiveOnEdge Sb T := by
  have continuity := RealAxis.continuous_readPoint (Sb.map (mapRingHom (Rat.castHom ℝ)))
  obtain ⟨δ,hδ,bound⟩ := (isCompact_Icc.prod compact).exists_forall_le' continuity.continuousOn
    (fun z hz => by change 0 < RealAxis.evalRat Sb z.1 z.2; rw [speed,normSq_pos]; exact away _ hz.2 _)
  exact ⟨δ,hδ,fun x hx t ht => bound (x,t) ⟨hx,ht⟩⟩

end Pencil
end Waterdrop
