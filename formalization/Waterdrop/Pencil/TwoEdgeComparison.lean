module

public import Waterdrop.Analysis.RationalChord
public import Waterdrop.Pencil.BottomComparison

/-! The oriented difference of the two rational model edge integrals for one
row and one common set of signed brackets. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Set Complex MeasureTheory PlanarDynamics ResidueWeights RealAxis ChordKernel
open scoped Polynomial

/-- All coefficients of the chord are rational. The reference is the real
cutoff polynomial already fixed by the bottom edge. -/
structure MatchedChord {ι : Type*} {J : ℝ → ℝ} {p : ι → ℝ} (B : SignedBrackets J 0 (1/2) p)
    (b : ℕ) (δ : ℝ) (V S : ℚ[X][X]) (P : ℝ[X]) where
  ξ : ℚ
  ℓ : ℚ
  profile : ℚ[X]
  scale : 0 < ξ ∧ (ξ:ℝ) < δ ∧ 0 < (momentMatrix b ξ).det
  translation : 0 < ℓ ∧ (ℓ:ℝ) < 1/2
  degree : profile.degree < (b : WithBot ℕ)
  reference : let f := fun t => edgeIntegral (C profile) (chordSpeed ξ ℓ) t - P.eval t
    ∃ e < B.margin/8, ∀ t ∈ Icc (-1/2:ℝ) (1/2), DifferentiableAt ℝ f t ∧ max |f t| |deriv f t| ≤ e
  boundary : let g := fun t => edgeIntegral V S t - edgeIntegral (C profile) (chordSpeed ξ ℓ) t
    ∃ e < B.margin/4, ∀ t ∈ bracketInputs B, DifferentiableAt ℝ g t ∧
      max |g t-J t| |deriv g t-deriv J t| ≤ e

/-- This construction applies to the very same brackets and bottom data,
without changing any of the pencil parameters. -/
theorem matchedChord_of_bottom {ι : Type*} {J : ℝ → ℝ} {p : ι → ℝ}
    (B : SignedBrackets J 0 (1/2) p) {b : ℕ} (hb : 0 < b) {δ : ℝ} (hp : 0 < δ)
    (V S : ℚ[X][X]) (P : ℝ[X]) (deg : P.degree < (b : WithBot ℕ))
    {O : Set ℝ} (ho : IsOpen O) (sub : bracketInputs B ⊆ O)
    (hg : ContDiffOn ℝ 1 (fun t => edgeIntegral V S t - P.eval t) O)
    (err : ∃ e < B.margin/8, ∀ t ∈ bracketInputs B,
      max |edgeIntegral V S t - P.eval t - J t| |deriv (fun u => edgeIntegral V S u - P.eval u) t - deriv J t| ≤ e) :
    Nonempty (MatchedChord B b δ V S P) := by
  obtain ⟨ξ,hξ,small,rank,matchTarget⟩ := rational_chord hb hp
  obtain ⟨ℓ,hℓ,half,T,degT,ref⟩ := matchTarget P deg (B.margin/8) (by linarith [B.positive])
  refine ⟨⟨ξ,ℓ,T,⟨hξ,small,rank⟩,⟨hℓ,half⟩,degT,ref,?_⟩⟩
  obtain ⟨e,he,bot⟩ := err
  obtain ⟨d,hd,chord⟩ := ref
  let f := fun t => edgeIntegral V S t - P.eval t
  let h := fun t => edgeIntegral (C T) (chordSpeed ξ ℓ) t - P.eval t
  have eqn : (fun t => edgeIntegral V S t-edgeIntegral (C T) (chordSpeed ξ ℓ) t) = fun t => f t-h t := by
    funext t
    dsimp [f,h]
    ring
  refine ⟨e+d,by linarith,?_⟩
  intro t ht
  have df : DifferentiableAt ℝ f t := (hg.contDiffAt (ho.mem_nhds (sub ht))).differentiableAt (by simp)
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  have loc := B.endpoints i
  obtain ⟨dh,bh⟩ := chord t ⟨by linarith [hi.1,loc.1],hi.2.trans loc.2.2.2.le⟩
  obtain ⟨v,s⟩ := max_le_iff.mp (bot t ht)
  obtain ⟨u,r⟩ := max_le_iff.mp bh
  dsimp only
  rw [eqn]
  refine ⟨df.sub dh,max_le ?_ ?_⟩
  · rw [show edgeIntegral V S t-edgeIntegral (C T) (chordSpeed ξ ℓ) t = f t-h t from congrFun eqn t,
      sub_right_comm (f t) (h t) (J t)]
    exact (abs_sub ..).trans (add_le_add v u)
  · rw [deriv_fun_sub df dh,sub_right_comm]
    exact (abs_sub ..).trans (add_le_add s r)

/-- Every admissible row has rational models for both oriented edges, a single
cutoff, the exact leading-coefficient saving and a common C¹ error on all
brackets. The real reference is identified with the paper's finite integral. -/
theorem admissible_two_edge_comparison {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) {δ : ℝ} (hp : 0 < δ) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let s := A.s.toNat
    let L := rule.order
    let b := A.b.toNat
    let Q := numeratorDegree n L A.qStar.toNat
    ∃ (η γ τ K : ℚ) (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]),
      0<η ∧ 0<γ ∧ 0<K ∧ (τ:ℝ) ∈ Ioo 0 1 ∧ R.Monic ∧ R.natDegree=Q ∧
      (A.correction=0 → R=X^Q ∧ c=0) ∧
      (∀ i<n, (R.map (Rat.castHom ℝ)).eval (fixedNode n τ i)≠0) ∧
      let Rr := R.map (Rat.castHom ℝ)
      let Rc := lift Rr
      let Gc := G.map CoefficientFields.gaussianRationals.subtype
      let V := lastCoefficient n s L η γ τ Rr Gc c
      let J := fun t => imaginaryPeriod n s L η γ τ K t c Rc Gc
      lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*Gc-1 ∧
      V≠0 ∧ V.natDegree+1+A.k.toNat+A.correction.toNat=2*n ∧ (V.natDegree:ℤ)+1≤A.last ∧
      ∃ p : Fin (Allocation.rowCount A rule).toNat → ℝ, Function.Injective p ∧
        (∀ i, p i ∈ Ioo 0 (1/2:ℝ) ∧ J (p i)=0 ∧ deriv J (p i)≠0) ∧
      ∃ B : SignedBrackets J 0 (1/2) p, ∃ M : ℕ, 0<M ∧
        ∃ (Vb Sb : ℚ[X][X]) (P : ℝ[X]),
          (∀ x t : ℝ, evalRat Vb x t = M*readPoint (M*x) t (bottomNumerator n s L η γ τ c Rr Gc)) ∧
          (∀ x t : ℝ, evalRat Sb x t = normSq ((pencilAt n s η γ τ t).eval ((M*x:ℝ):ℂ))) ∧
          positiveOnEdge Sb (bracketInputs B) ∧
          (∀ i, (Vb.coeff i).degree = ((bottomNumerator n s L η γ τ c Rr Gc).coeff i).degree) ∧
          P.degree < (b : WithBot ℕ) ∧
          (∀ t : ℝ, P.eval t = (∫ x in -(M:ℝ)..(M:ℝ), axisReference n s L b η γ τ c Rc Gc t x).im) ∧
          Nonempty (MatchedChord B b δ Vb Sb P) := by
  obtain ⟨η,γ,τ,K,R,c,G,he,hg,hK,hτ,mon,degree,raw,nodes,inv,nz,saving,cap,U,_,_,p,inj,zeros,B,
    ho,sub,_,_,M,hM,Vb,Sb,P,hV,hS,speed,exactDeg,deg,ref,dg,_,err⟩ := admissible_bottom_period_comparison ok
  have tests := of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  have order : (rule.order:ℤ)+1 ≤ (Allocation.parameters D m r rule).b := tests.2.2.2.2.2.2.2.1
  exact ⟨η,γ,τ,K,R,c,G,he,hg,hK,hτ,mon,degree,raw,nodes,inv,nz,saving,cap,p,inj,zeros,B,
    M,hM,Vb,Sb,P,hV,hS,speed,exactDeg,deg,ref,matchedChord_of_bottom B (by omega) hp Vb Sb P deg ho sub dg err⟩

/-- Maximizing rows for either region retain the same rational two-edge data. -/
theorem guarantee_two_edge_comparison (D : ℕ) (hD : 12 ≤ D) (r : Region) {δ : ℝ} (hp : 0 < δ) :
    ∃ m rule, Allocation.admissible D m r rule = true ∧
      let A := Allocation.parameters D m r rule
      let n := A.n.toNat
      let s := A.s.toNat
      let L := rule.order
      Allocation.rowCount A rule = (Allocation.guarantee D r:ℤ) ∧
      ∃ (η γ τ K : ℚ) (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]),
        R.Monic ∧ R.natDegree = numeratorDegree n L A.qStar.toNat ∧
        let Rr := R.map (Rat.castHom ℝ)
        let Gc := G.map CoefficientFields.gaussianRationals.subtype
        let J := fun t => imaginaryPeriod n s L η γ τ K t c (lift Rr) Gc
        ∃ p : Fin (Allocation.guarantee D r) → ℝ, Function.Injective p ∧
          (∀ i, J (p i)=0 ∧ deriv J (p i)≠0) ∧ ∃ B : SignedBrackets J 0 (1/2) p,
          ∃ M : ℕ, 0<M ∧ ∃ (Vb Sb : ℚ[X][X]) (P : ℝ[X]),
            (∀ x t : ℝ, evalRat Vb x t = M*readPoint (M*x) t (bottomNumerator n s L η γ τ c Rr Gc)) ∧
            (∀ x t : ℝ, evalRat Sb x t = normSq ((pencilAt n s η γ τ t).eval ((M*x:ℝ):ℂ))) ∧
            positiveOnEdge Sb (bracketInputs B) ∧
            (∀ t : ℝ, P.eval t = (∫ x in -(M:ℝ)..(M:ℝ),
              axisReference n s L A.b.toNat η γ τ c (lift Rr) Gc t x).im) ∧
            Nonempty (MatchedChord B A.b.toNat δ Vb Sb P) := by
  obtain ⟨m,rule,ok,row⟩ := (Allocation.guarantee_isGreatest D hD r).1
  obtain ⟨η,γ,τ,K,R,c,G,_,_,_,_,mon,degree,_,_,_,_,_,_,p,inj,zeros,B,M,hM,Vb,Sb,P,hV,hS,
    speed,_,_,ref,pair⟩ := admissible_two_edge_comparison ok hp
  refine ⟨m,rule,ok,row,η,γ,τ,K,R,c,G,mon,degree,?_⟩
  have count := congrArg Int.toNat row
  simp only [Int.toNat_natCast] at count
  rw [← count]
  exact ⟨p,inj,fun i => (zeros i).2,B,M,hM,Vb,Sb,P,hV,hS,speed,ref,pair⟩

end Waterdrop.Pencil
