module

public import Waterdrop.Dynamics.BoundaryWitness
public import Waterdrop.Dynamics.CorrectionDegree

@[expose] public section

/-! Exact degrees of both drift components and of both components of the
corrected field throughout a common interval of perturbation parameters. -/

noncomputable section
namespace Waterdrop
open Lens Lens.ChordExtension Allocation MvPolynomial

theorem Pencil.RawDegrees.drift {D : ℕ} {r : Region} {p : Parameters} {a b S : ChordExtension.Family}
    (data : Pencil.RawDegrees D r p a b S) (σ : ℚ) (j : Fin 2) :
    ((energyFamily p σ a b S).drift j).totalDegree=(evenDegree D).toNat := by
  let A := energyFamily p σ a b S
  have fits := data.speed_order
  have hm := data.order
  have speed : A.S.totalDegree=(evenDegree D).toNat-p.m := data.speed σ
  have sn : A.S≠0 := by
    intro h
    rw [h,totalDegree_zero] at speed
    omega
  have hn (i : Fin 2) : pderiv i A.H≠0 := by
    have eqn : (pderiv i A.H).totalDegree=p.m := data.partials i
    intro h
    rw [h,totalDegree_zero] at eqn
    omega
  have product (i : Fin 2) : (A.S*pderiv i A.H).totalDegree=(evenDegree D).toNat := by
    rw [totalDegree_mul_of_isDomain sn (hn _),speed]
    change (evenDegree D).toNat-p.m+(pderiv i p.H).totalDegree=_
    rw [data.partials]
    omega
  fin_cases j
  · exact product 1
  · exact (totalDegree_neg _).trans (product 0)

theorem Pencil.RawDegrees.perturbation_le {D : ℕ} {r : Region} {p : Parameters} {a b S : ChordExtension.Family}
    (data : Pencil.RawDegrees D r p a b S) (σ : ℚ) (j : Fin 2) :
    ((energyFamily p σ a b S).perturbation j).totalDegree≤(numeratorBudget D r).toNat := by
  fin_cases j
  · exact (totalDegree_neg _).le.trans (data.numerators σ).2
  · exact (data.numerators σ).1

theorem Allocation.corrected_max {D m n : ℕ} (r : Region) (hm : 2 ≤ m) (fits : m<(evenDegree D).toNat)
    (low : n≤(numeratorBudget D r).toNat) :
    max (evenDegree D).toNat (if r=.closedLens ∧ D%2=0 then n
      else max n ((evenDegree D).toNat-m+Family.correctionOrder D m))=D := by
  have de : (evenDegree D).toNat=D-D%2 := by unfold evenDegree; omega
  rw [de] at fits ⊢
  have cap : n≤D := low.trans (by
    cases r with
    | plane => unfold numeratorBudget; split <;> omega
    | closedLens => simp [numeratorBudget])
  cases r <;> by_cases parity : D%2=0 <;>
    simp [Family.correctionOrder,parity,max_def] <;> (try split_ifs) <;> omega

theorem Pencil.RawDegrees.corrected_field_degree {D : ℕ} {r : Region} {p : Parameters}
    {a b S : ChordExtension.Family} (data : Pencil.RawDegrees D r p a b S) (σ k s t : ℚ)
    (ε : ℝ) (j : Fin 2) :
    let A := energyFamily p σ a b S
    let F := A.appendixFamily D p.m r k s t
    (F.perturbation j).totalDegree=(if r=.closedLens ∧ D%2=0 then (A.perturbation j).totalDegree
      else max (A.perturbation j).totalDegree (A.S.totalDegree+Family.correctionOrder D p.m)) →
    (F.field ε j).totalDegree=max (F.drift j).totalDegree (F.perturbation j).totalDegree →
    (F.field ε j).totalDegree=D := by
  intro A F power degree
  have same : F.drift j=A.drift j := rfl
  have sp : A.S.totalDegree=(evenDegree D).toNat-p.m := data.speed σ
  rw [degree,same,data.drift,power,sp]
  exact corrected_max r data.order data.speed_order (data.perturbation_le σ j)

end Waterdrop
