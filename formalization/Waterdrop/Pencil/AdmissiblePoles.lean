module

public import Waterdrop.Pencil.PoleWindows
public import Waterdrop.Pencil.AllocationSaving

/-! The same rational pencil realizes the all-window root classification
and the exact highest input degree for every admissible allocation. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Set CoefficientFields ResidueWeights
open scoped Polynomial

theorem admissible_tail_positive {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) : 0 < (Allocation.parameters D m r rule).s.toNat := by
  let A := Allocation.parameters D m r rule
  have tests := of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  obtain ⟨_,_,_,_,_,_,room,cap,_,tail,_⟩ := tests
  change A.k ≤ A.q-A.n at room
  change (rule.order:ℤ)+1 ≤ A.b at cap
  change A.qStar-A.n+2 ≤ (A.b+1)*A.s at tail
  have kpos : 0≤A.k := by dsimp [A,Allocation.parameters]; split <;> omega
  have star : A.q ≤ A.qStar := by dsimp [A,Allocation.parameters]; split <;> omega
  have pos : 0<A.s := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos (show 0≤A.b+1 by omega) bad
    omega
  change 0<A.s.toNat
  omega

/-- The height and scale thresholds can be restricted simultaneously for
the geometric and algebraic conclusions. All construction parameters may
be taken rational; each smaller permitted positive rational scale works. -/
theorem admissible_pole_windows {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) (U : ℝ) (hU : 0≤U) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let s := A.s.toNat
    let L := rule.order
    let Q := numeratorDegree n L A.qStar.toNat
    ∃ η₀ > (0:ℝ), ∀ η : ℚ, (η:ℝ) ∈ Ioo 0 η₀ →
      (∀ j≤n, ∀ u : ℝ, |u|≤U → windowInput n j η u ∈ Ioo 0 (1/2:ℝ)) ∧
      (∀ j k, j<k → k≤n → ∀ u v : ℝ, |u|≤U → |v|≤U → windowInput n j η u < windowInput n k η v) ∧
      ∃ γ₀ > (0:ℝ), ∀ γ : ℚ, (γ:ℝ) ∈ Ioo 0 γ₀ → ∃ K : ℚ, 0<K ∧
        ∃ τ₀ > (0:ℝ), ∀ τ : ℚ, (τ:ℝ) ∈ Ioo 0 τ₀ →
          (τ:ℝ) < 1 ∧ WindowRoots n s η γ τ U K ∧
          ∃ (R : ℚ[X]) (c : ℚ) (G : gaussianRationals[X]),
            R.Monic ∧ R.natDegree = Q ∧ (A.correction = 0 → R = X^Q ∧ c = 0) ∧
            (∀ i<n, (R.map (Rat.castHom ℝ)).eval (fixedNode n τ i) ≠ 0) ∧
            lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ * G.map gaussianRationals.subtype - 1 ∧
            let V := lastCoefficient n s L η γ τ (R.map (Rat.castHom ℝ)) (G.map gaussianRationals.subtype) c
            V ≠ 0 ∧ V.natDegree+1+A.k.toNat+A.correction.toNat = 2*n ∧ (V.natDegree:ℤ)+1 ≤ A.last := by
  let A := Allocation.parameters D m r rule
  obtain ⟨a,ha,alg⟩ := admissible_degree_saving ok
  obtain ⟨b,hb,geom⟩ := pole_windows A.n.toNat (admissible_tail_positive ok) U hU
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro η hη
  obtain ⟨range,order,g,hg,tails⟩ := geom η ⟨hη.1,hη.2.trans_le (min_le_right ..)⟩
  refine ⟨range,order,g,hg,?_⟩
  intro γ hγ
  obtain ⟨K,hK,d,hd,windows⟩ := tails γ hγ
  obtain ⟨e,he,data⟩ := alg η ⟨hη.1,hη.2.trans_le (min_le_left ..)⟩ γ
  refine ⟨K,hK,min 1 (min d e),lt_min zero_lt_one (lt_min hd he),?_⟩
  intro τ hτ
  obtain ⟨one,bounds⟩ := lt_min_iff.mp hτ.2
  obtain ⟨left,right⟩ := lt_min_iff.mp bounds
  exact ⟨one,windows τ ⟨hτ.1,left⟩, data τ ⟨hτ.1,right⟩⟩

end Waterdrop.Pencil
