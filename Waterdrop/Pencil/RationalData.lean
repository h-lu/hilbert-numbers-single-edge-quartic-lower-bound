module

public import Waterdrop.Algebra.ProjectionField
public import Waterdrop.Pencil.DegreeSaving

/-! Rational coefficients for the actual pencil, signed moments, and its
modular inverse. The field calculations hold in any real subfield. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Finset CoefficientFields ResidueWeights
open scoped Polynomial

private theorem sign_mem (S : Subfield ℝ) (n i : ℕ) : nodeSign n i ∈ S := by
  unfold nodeSign
  split
  · exact S.neg_mem (natCast_mem S 4)
  · exact natCast_mem S 4

theorem fixedNode_mem (S : Subfield ℝ) {τ : ℝ} (hτ : τ ∈ S) (n i : ℕ) : fixedNode n τ i ∈ S :=
  S.mul_mem (sign_mem S n (i+1)) (S.pow_mem hτ _)

private theorem platform_mem (S : Subfield ℝ) {η : ℝ} (hη : η ∈ S) (n i : ℕ) :
    platform n η i ∈ complexify S := by
  have heights (j : ℕ) : height n j ∈ S := by
    induction j with
    | zero => exact S.inv_mem (S.pow_mem (natCast_mem S 8) _)
    | succ j ih =>
      unfold height
      split
      · exact ih
      · exact S.mul_mem (natCast_mem S 8) ih
  exact ⟨S.div_mem (S.pow_mem (natCast_mem S 4) _) (S.pow_mem (natCast_mem S 4) _),
    S.mul_mem hη (heights i)⟩

theorem fixedPoly_mem (S : Subfield ℝ) {η γ τ : ℝ} (hη : η ∈ S) (hγ : γ ∈ S) (hτ : τ ∈ S)
    (n s : ℕ) : fixedPoly n s η γ τ ∈ polynomials (complexify S) := by
  let K := complexify S
  let P := polynomials K
  let a := fun i => (fixedNode n τ i : ℂ)
  have nodes (J : Finset ℕ) : nodal J a ∈ P := nodal_mem K J (fun i _ => ofReal_mem (fixedNode_mem S hτ n i))
  have unitI : Complex.I ∈ K := ⟨S.zero_mem,S.one_mem⟩
  have tail : tailPoly s γ ∈ P := P.mul_mem (P.mul_mem (C_mem K (K.inv_mem (ofReal_mem hγ))) (X_mem K))
    (P.pow_mem (P.sub_mem P.one_mem (P.mul_mem (C_mem K unitI) (X_mem K))) _)
  have eq : fixedPoly n s η γ τ =
      HermiteJet.cleared (range n) a (jump (platform n η)) (platform n η 0) (tailPoly s γ) := by
    simp [fixedPoly,pencilPoly,a,fixedNode,SeparatedMoments.node]
  rw [eq]
  refine P.add_mem (P.mul_mem (nodes _) (P.add_mem (C_mem K (platform_mem S hη n 0)) tail)) ?_
  exact P.sum_mem fun i _ => P.mul_mem (P.mul_mem
    (C_mem K (K.sub_mem (platform_mem S hη n (i+1)) (platform_mem S hη n i))) (X_mem K)) (nodes _)

theorem signedWeight_mem (S : Subfield ℝ) {η γ τ : ℝ} (hη : η ∈ S) (hγ : γ ∈ S) (hτ : τ ∈ S)
    (n s L q i : ℕ) : signedWeight n s L q η γ τ i ∈ S := by
  let K := complexify S
  have x := fixedNode_mem S hτ n i
  have val : (fixedPoly n s η γ τ).eval (fixedNode n τ i : ℂ) ∈ K :=
    eval_mem K (fixedPoly_mem S hη hγ hτ n s) (ofReal_mem x)
  have slope : ((fixedPoly n s η γ τ).derivative.eval (fixedNode n τ i : ℂ)).im ∈ S :=
    (eval_mem K (derivative_mem K (fixedPoly_mem S hη hγ hτ n s)) (ofReal_mem x)).2
  have nodes (J : Finset ℕ) := nodal_mem S J (fun j _ => fixedNode_mem S hτ n j)
  have diff (J : Finset ℕ) := eval_mem S (derivative_mem S (nodes J)) x
  refine S.mul_mem ?_ (S.pow_mem x q)
  unfold kappa
  split
  · exact S.div_mem (S.mul_mem (S.neg_mem (natCast_mem S L)) slope)
      (S.mul_mem (S.mul_mem (S.pow_mem val.1 _) (diff _)) (diff _))
  · exact S.div_mem (K.pow_mem (K.inv_mem val) L).2 (S.mul_mem (diff _) (eval_mem S (nodes _) x))

/-- A representative over the Gaussian rationals exists for the same fixed
divisor and pencil used by the projected coefficient. -/
theorem rational_inverse {η γ τ : ℝ} (hη : η ∈ rationalReals) (hγ : γ ∈ rationalReals)
    (hτ : τ ∈ rationalReals) (interval : τ ∈ Set.Ioo 0 1) (n s L : ℕ) :
    ∃ G : gaussianRationals[X], lift (fixedDivisor n L τ) ∣
      fixedPoly n s η γ τ * G.map gaussianRationals.subtype - 1 := by
  let a := fun i => (fixedNode n τ i : ℂ)
  have b : lift (fixedDivisor n L τ) = (nodal (range n) a)^L * nodal (markedNodes n) a := by
    simp only [fixedDivisor,lift,Polynomial.map_mul,Polynomial.map_pow]
    rw [show (nodal (range n) (fixedNode n τ)).map Complex.ofRealHom = _ from lift_nodal _ _,
      show (nodal (markedNodes n) (fixedNode n τ)).map Complex.ofRealHom = _ from lift_nodal _ _]
  have node (J : Finset ℕ) : nodal J a ∈ polynomials gaussianRationals :=
    nodal_mem _ J (fun i _ => ofReal_mem (fixedNode_mem _ hτ n i))
  rw [b]
  apply inverse_over_subfield _ (fixedPoly_mem _ hη hγ hτ n s)
    ((polynomials gaussianRationals).mul_mem ((polynomials gaussianRationals).pow_mem (node _) L) (node _))
  exact (HermiteJet.fixed_divisor (filter_subset ..) (fixedPoly_node_conditions n s η γ interval).1 L).1

/-- Descent of the actual interpolation pair at rational parameters. -/
theorem rational_interpolant {n s L q k : ℕ} (hn : 0<n) {η γ τ : ℝ}
    (hη : η ∈ rationalReals) (hγ : γ ∈ rationalReals) (hτ : τ ∈ rationalReals)
    (h : CenteredMoments.Nondegenerate (range n) (fixedNode n τ) (signedWeight n s L q η γ τ) k)
    {u : ℝ[X] × ℝ} (hu : SeparatedMoments.Solves n k (fixedNode n τ) (signedWeight n s L q η γ τ) u) :
    ∃ (p : ℚ[X]) (c : ℚ), u = (p.map (Rat.castHom ℝ), (c:ℝ)) := by
  choose a ha using fun i => RingHom.mem_fieldRange.mp (fixedNode_mem _ hτ n i)
  choose w hw using fun i => RingHom.mem_fieldRange.mp (signedWeight_mem _ hη hγ hτ n s L q i)
  have ea : (fun i => (a i : ℝ)) = fixedNode n τ := funext ha
  have ew : (fun i => (w i : ℝ)) = signedWeight n s L q η γ τ := funext hw
  rw [← ea,← ew] at h hu
  obtain ⟨v,_,eq⟩ := SeparatedMoments.rational_solution hn a w h
  exact ⟨v.1,v.2,eq u hu⟩

/-- The complete real-axis numerator and the quadratic speed of (3.2) have
rational bivariate representatives for these same pencil data. -/
theorem rational_projection (n s L : ℕ) (η γ τ c : ℚ) (R : ℚ[X]) (G : gaussianRationals[X]) :
    let ρ := Rat.castHom ℝ
    let A := nodal (range n) (fixedNode n τ)
    let F := fixedPoly n s η γ τ
    ∃ V S : ℚ[X][X],
      V.map (mapRingHom ρ) = RealAxis.projected A (fixedDivisor n L τ) (R.map ρ) F
        (G.map gaussianRationals.subtype) c L ∧
      S.map (mapRingHom ρ) = Projection.speed A F := by
  let ρ := Rat.castHom ℝ
  have rat (x : ℚ) : (x:ℝ) ∈ rationalReals := ρ.mem_fieldRange_self x
  have nodes (J : Finset ℕ) := nodal_mem rationalReals J (fun i _ => fixedNode_mem _ (rat τ) n i)
  have hb := (polynomials rationalReals).mul_mem ((polynomials rationalReals).pow_mem (nodes (range n)) L)
    (nodes (markedNodes n))
  have hr : R.map ρ ∈ polynomials rationalReals :=
    (coeff_iff _ _).mpr fun i => by rw [coeff_map]; exact rat (R.coeff i)
  have hg : G.map gaussianRationals.subtype ∈ polynomials gaussianRationals :=
    (lifts_iff_liftsRing _ _).mp ((mem_lifts _).mpr ⟨G,rfl⟩)
  have bounds := ProjectionField.all_coeff_mem (nodes (range n)) hb ((nodal_monic.pow _).mul nodal_monic)
    hr (fixedPoly_mem _ (rat η) (rat γ) (rat τ) n s) hg (rat c) L
  have descend (p : ℝ[X][X]) (h : ∀ i, p.coeff i ∈ polynomials rationalReals) :
      ∃ v : ℚ[X][X], v.map (mapRingHom ρ) = p := by
    apply (mem_lifts _).mp
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    apply (mem_lifts _).mp
    apply (lifts_iff_coeff_lifts _).mpr
    intro j
    exact RingHom.mem_fieldRange.mp ((coeff_iff _ _).mp (h i) j)
  obtain ⟨V,hV⟩ := descend _ (fun i => (bounds i).2.2)
  obtain ⟨S,hS⟩ := descend _ (fun i => (bounds i).1)
  exact ⟨V,S,hV,hS⟩

end Waterdrop.Pencil
