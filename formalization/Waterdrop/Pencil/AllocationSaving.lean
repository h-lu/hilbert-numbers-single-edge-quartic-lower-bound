module

public import Waterdrop.Pencil.RationalData

/-! The numerator degree Q=q⋆+Ln+g and the exact last-block test of (5.3)
for every admitted integer row, including the zero-correction moment rows. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Finset Filter CoefficientFields ResidueWeights SeparatedMoments
open scoped Polynomial Topology

theorem markedNodes_image (n : ℕ) :
    (markedNodes n).image Nat.succ = (Allocation.marked n).toFinset := by
  ext j
  simp only [mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (mem_filter.mp hi).2
  · intro hj
    obtain ⟨range_j,mark⟩ := List.mem_filter.mp hj
    have bound := List.mem_range.mp range_j
    have two := (of_decide_eq_true mark).1
    refine ⟨j-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
    rwa [show j-1+1 = j by omega]

theorem markedNodes_card (n : ℕ) : (markedNodes n).card = (Allocation.marked n).length := by
  rw [← Finset.card_image_of_injective _ Nat.succ_injective,markedNodes_image,List.toFinset_card_of_nodup]
  exact (List.nodup_range ..).filter _

def numeratorDegree (n L qStar : ℕ) : ℕ := qStar + L*n + (Allocation.marked n).length

theorem monomial_budget {n L qStar k : ℕ} (room : n+k ≤ qStar) :
    (L+1)*n + (markedNodes n).card ≤ numeratorDegree n L qStar-k := by
  rw [markedNodes_card,numeratorDegree,Nat.add_mul,one_mul]
  omega

private theorem correction_cases (D m : ℕ) (r : Region) (rule : Allocation.Rule) :
    let A := Allocation.parameters D m r rule
    (A.correction = 0 ∧ A.k = 0) ∨ A.correction = 1 := by
  let A := Allocation.parameters D m r rule
  have line : A.correction = (if rule.usesMoments && decide (2*A.n>A.last) then 1 else 0) := rfl
  have poly : A.k = (if rule.usesMoments then max (2*A.n-A.last-A.correction) 0 else 0) := rfl
  change (A.correction = 0 ∧ A.k = 0) ∨ A.correction = 1
  cases use : rule.usesMoments with
  | false => simp [line,poly,use]
  | true =>
    by_cases exceed : 2*A.n>A.last
    · simp [line,use,exceed]
    · left
      rw [poly,line]
      simp [use,exceed]
      omega

/-- In both regions, every admissible row has rational algebraic data with
its exact prescribed numerator and last-coefficient degrees. The positive
thresholds permit all subsequent choices of smaller rational parameters. -/
theorem admissible_degree_family {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let L := rule.order
    let Q := numeratorDegree n L A.qStar.toNat
    ∃ η₀ > (0:ℝ), ∀ η : ℚ, (η:ℝ) ∈ Set.Ioo 0 η₀ → ∀ γ : ℚ,
      ∃ p : ℝ → ℝ[X], InterpolantLimits n A.k.toNat p ∧
      ∃ τ₀ > (0:ℝ), ∀ τ : ℚ, (τ:ℝ) ∈ Set.Ioo 0 τ₀ →
      ∃ (R : ℚ[X]) (c : ℚ) (G : gaussianRationals[X]),
        R.map (Rat.castHom ℝ) = X^(Q-A.k.toNat)*p τ ∧
        R.Monic ∧ R.natDegree = Q ∧ (A.correction = 0 → R = X^Q ∧ c = 0) ∧
        (∀ i<n, (R.map (Rat.castHom ℝ)).eval (fixedNode n τ i) ≠ 0) ∧
        lift (fixedDivisor n L τ) ∣ fixedPoly n A.s.toNat η γ τ * G.map gaussianRationals.subtype - 1 ∧
        let V := lastCoefficient n A.s.toNat L η γ τ (R.map (Rat.castHom ℝ)) (G.map gaussianRationals.subtype) c
        V ≠ 0 ∧ V.natDegree+1+A.k.toNat+A.correction.toNat = 2*n ∧ (V.natDegree:ℤ)+1 ≤ A.last := by
  let A := Allocation.parameters D m r rule
  let n := A.n.toNat
  let k := A.k.toNat
  let L := rule.order
  let Q := numeratorDegree n L A.qStar.toNat
  let q := Q-k
  have tests := of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  obtain ⟨_,_,_,_,hn,hk,hq,_,_,_,last⟩ := tests
  change 2 ≤ A.n at hn
  change A.k ≤ A.n-2 at hk
  change A.k ≤ A.q-A.n at hq
  change 2*A.n-A.k-A.correction ≤ A.last at last
  have nonneg : 0 ≤ A.k := by dsimp [A,Allocation.parameters]; split <;> omega
  have star : A.q ≤ A.qStar := by dsimp [A,Allocation.parameters]; split <;> omega
  have cases := correction_cases D m r rule
  change (A.correction=0 ∧ A.k=0) ∨ A.correction=1 at cases
  have room : n+k ≤ A.qStar.toNat := by dsimp [n,k]; omega
  have inner : k+2 ≤ n := by dsimp [n,k]; omega
  have pos : 0 < L := by dsimp [L]; cases rule <;> decide
  have budget : (L+1)*n+(markedNodes n).card ≤ q := monomial_budget room
  have add : q+k = Q := by dsimp [q,Q,numeratorDegree]; omega
  have fits (d : ℕ) (degree : d+1+k+A.correction.toNat=2*n) : (d:ℤ)+1 ≤ A.last := by
    dsimp [n,k] at degree
    omega
  have allη := (corrected_degree_saving pos inner budget).and
    ((uncorrected_degree_saving pos (by omega : 0<n) budget).and (signedWeight_separation pos budget))
  obtain ⟨η₀,hη₀,heights⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp allη
  refine ⟨η₀,hη₀,?_⟩
  intro η hη γ
  obtain ⟨corrected,uncorrected,separated⟩ := heights hη
  obtain ⟨u,solution,limits⟩ := corrected A.s.toNat γ
  obtain ⟨hw,hs⟩ := separated A.s.toNat γ
  have nondeg := range_nondegenerate (by omega : k<n)
    (geometric_separation (fun i (_ : i<n) => nodeSign_ne n (i+1)) _ hw hs)
  have allτ := solution.and ((uncorrected A.s.toNat γ).and (nondeg.and
    (show ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ∈ Set.Ioo 0 1 from Ioo_mem_nhdsGT (by norm_num))))
  obtain ⟨τ₀,hτ₀,scales⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp allτ
  let family : ℝ → ℝ[X] := if A.correction=0 then fun _ => 1 else fun τ => (u τ).1
  have profile : InterpolantLimits n k family := by
    rcases cases with ⟨z,zk⟩|one
    · simpa [family,k,z,zk] using monomial_interpolant_limits n
    · simpa [family,one,InterpolantLimits] using limits
  refine ⟨family,profile,τ₀,hτ₀,?_⟩
  intro τ hτ
  obtain ⟨⟨sol,_,_,monic,deg,nodes,_,corr⟩,⟨_,_,raw⟩,regular,interval⟩ := scales hτ
  have rat (x : ℚ) : (x:ℝ) ∈ rationalReals := (Rat.castHom ℝ).mem_fieldRange_self x
  obtain ⟨G,inv⟩ := rational_inverse (rat η) (rat γ) (rat τ) interval n A.s.toNat L
  rcases cases with ⟨zero,zeroK⟩|one
  · have kz : k=0 := by simp [k,zeroK]
    have qQ : q=Q := by simpa [kz] using add
    obtain ⟨nz,degree⟩ := raw _ inv
    refine ⟨X^q,0,G,by change ((X^q : ℚ[X]).map _) = X^q*family τ; simp [family,zero],monic_X_pow q,by simpa using qQ,fun _ => ⟨by rw [qQ],rfl⟩,?_,inv,?_⟩
    · intro i _
      simpa using pow_ne_zero q ((fixedNode_distinct n interval).2 i)
    · simp only [Polynomial.map_pow,Polynomial.map_X,Rat.cast_zero]
      have count : (lastCoefficient n A.s.toNat L η γ τ (X^q) (G.map gaussianRationals.subtype) 0).natDegree
          + 1 + k + A.correction.toNat = 2*n := by simpa [kz,zero] using degree
      exact ⟨nz,count,fits _ count⟩
  · obtain ⟨p,c,eq⟩ := rational_interpolant (by omega : 0<n) (rat η) (rat γ) (rat τ) regular sol
    let R : ℚ[X] := X^q*p
    have mapR : R.map (Rat.castHom ℝ) = X^q*(u τ).1 := by simp [R,eq]
    have castC : (c:ℝ) = (u τ).2 := by rw [eq]
    have mon : R.Monic := monic_map_iff.mp (mapR.symm ▸ monic)
    have rd : R.natDegree = Q := by
      rw [← natDegree_map_eq_of_injective (Rat.castHom ℝ).injective R,mapR,deg,add]
    obtain ⟨nz,degree⟩ := corr _ inv
    refine ⟨R,c,G,by simpa [q,k,family,one] using mapR,mon,rd,fun z => (one_ne_zero (one.symm.trans z)).elim,?_,inv,?_⟩
    · rw [mapR]
      exact nodes
    · simp only [mapR,castC]
      have count : (lastCoefficient n A.s.toNat L η γ τ (X^q*(u τ).1) (G.map gaussianRationals.subtype)
          (u τ).2).natDegree+1+k+A.correction.toNat = 2*n := by rw [one]; omega
      exact ⟨nz,count,fits _ count⟩

/-- In both regions, every admissible row has rational algebraic data with
its exact prescribed numerator and last-coefficient degrees. The positive
thresholds permit all subsequent choices of smaller rational parameters. -/
theorem admissible_degree_saving {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let L := rule.order
    let Q := numeratorDegree n L A.qStar.toNat
    ∃ η₀ > (0:ℝ), ∀ η : ℚ, (η:ℝ) ∈ Set.Ioo 0 η₀ → ∀ γ : ℚ,
      ∃ τ₀ > (0:ℝ), ∀ τ : ℚ, (τ:ℝ) ∈ Set.Ioo 0 τ₀ →
      ∃ (R : ℚ[X]) (c : ℚ) (G : gaussianRationals[X]),
        R.Monic ∧ R.natDegree = Q ∧ (A.correction = 0 → R = X^Q ∧ c = 0) ∧
        (∀ i<n, (R.map (Rat.castHom ℝ)).eval (fixedNode n τ i) ≠ 0) ∧
        lift (fixedDivisor n L τ) ∣ fixedPoly n A.s.toNat η γ τ * G.map gaussianRationals.subtype - 1 ∧
        let V := lastCoefficient n A.s.toNat L η γ τ (R.map (Rat.castHom ℝ)) (G.map gaussianRationals.subtype) c
        V ≠ 0 ∧ V.natDegree+1+A.k.toNat+A.correction.toNat = 2*n ∧ (V.natDegree:ℤ)+1 ≤ A.last := by
  obtain ⟨a,ha,rows⟩ := admissible_degree_family ok
  refine ⟨a,ha,?_⟩
  intro η hη γ
  obtain ⟨_,_,b,hb,scales⟩ := rows η hη γ
  refine ⟨b,hb,?_⟩
  intro τ hτ
  obtain ⟨R,c,G,_,data⟩ := scales τ hτ
  exact ⟨R,c,G,data⟩

end Waterdrop.Pencil
