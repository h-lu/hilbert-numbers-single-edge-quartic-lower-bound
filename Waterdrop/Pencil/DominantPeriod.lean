module

public import Waterdrop.Pencil.ResidueDominance

/-! Simultaneous B.1 estimates for the actual rational corrected period.
Both derivatives and endpoints use the ordinary real window coordinate. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Complex Filter Polynomial Finset ResidueWeights
open scoped Polynomial Topology

def windowModel (n L k q j : ℕ) (η u : ℝ) :=
  (residueModel n L k q (largestActive n j) η (windowInput n j η u)).re

def upperReadout (n s L k q j : ℕ) (η γ : ℝ) (p : ℝ → ℝ[X]) (τ u : ℝ) : ℝ :=
  ((∑ i ∈ activeLabels n j, ordinaryResidue n s L q i η γ p τ (windowInput n j η u)) /
    (residueScale n L k q (largestActive n j) τ:ℂ)).re

def normalizedPeriod (n s L k q j : ℕ) (η γ τ K c : ℝ) (R G : ℂ[X]) (u : ℝ) :=
  imaginaryPeriod n s L η γ τ K (windowInput n j η u) c R G /
    (2*Real.pi*residueScale n L k q (largestActive n j) τ)

theorem all_weighted_residue_C1 {n s L k q : ℕ} (hn : 0<n) (hL : 0<L)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q) {η : ℝ} (hη : 0<η) (γ : ℝ)
    {p : ℝ → ℝ[X]} (limits : InterpolantLimits n k p) (W : ℕ → ℝ → ℝ) (smoothW : ∀ j, ContDiff ℝ 1 (W j)) (U : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ j≤n, ∀ u : ℝ, |u|≤U →
      let f := fun u => W j u * upperReadout n s L k q j η γ p τ u
      let g := fun u => W j u * windowModel n L k q j η u
      dist (g u) (f u) < ε ∧ dist (deriv g u) (deriv f u) < ε := by
  have each (j : ℕ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ u : ℝ, |u|≤U →
      let f := fun u => W j u * upperReadout n s L k q j η γ p τ u
      let g := fun u => W j u * windowModel n L k q j η u
      dist (g u) (f u) < ε ∧ dist (deriv g u) (deriv f u) < ε := by
    have smooth : ContDiff ℝ 1 (windowInput n j η) := by unfold windowInput; fun_prop
    have weight : ContDiff ℝ 1 (fun x : ℝ × ℝ => (W j x.2:ℂ)) :=
      ofRealCLM.contDiff.comp ((smoothW j).comp contDiff_snd)
    obtain ⟨v,d⟩ := WindowLimit.uniform_real (K := Set.Icc (-U) U) isCompact_Icc
      (fun u _ => (WindowLimit.of_smooth (weight.contDiffAt (x := (0,u)))).mul
        (upperResidue_limit (s := s) hn hL budget hη γ limits j _ smooth u))
    simp only [Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at v d
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp v ε hε,Metric.tendstoUniformlyOn_iff.mp d ε hε]
      with τ hv hd u hu
    exact ⟨hv u (abs_le.mp hu),hd u (abs_le.mp hu)⟩
  filter_upwards [(eventually_all_finset (range (n+1))).mpr (fun j _ => each j)] with τ hs j hj
  exact hs j (mem_range.mpr (by omega))

theorem all_upperResidue_C1 {n s L k q : ℕ} (hn : 0<n) (hL : 0<L)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q) {η : ℝ} (hη : 0<η) (γ : ℝ)
    {p : ℝ → ℝ[X]} (limits : InterpolantLimits n k p) (U : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ j≤n, ∀ u : ℝ, |u|≤U →
      let f := upperReadout n s L k q j η γ p τ
      let g := windowModel n L k q j η
      dist (g u) (f u) < ε ∧ dist (deriv g u) (deriv f u) < ε := by
  simpa only [one_mul] using all_weighted_residue_C1 (s := s) hn hL budget hη γ limits
    (fun _ _ => 1) (fun _ => contDiff_const) U hε

private theorem WindowRoots.normalized_germ {n s L k q j : ℕ} {η γ τ U : ℝ} {K : ℚ}
    (roots : WindowRoots n s η γ τ (U+1) K) (hK : 0<K) (ht : τ ∈ Set.Ioo 0 1) (hj : j≤n)
    (rangeInput : ∀ v : ℝ, |v|≤U+1 → windowInput n j η v ∈ Set.Ioo 0 (1/2:ℝ))
    (p : ℝ → ℝ[X]) (G : ℂ[X]) (c : ℝ)
    (inv : lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*G-1) {u : ℝ} (hu : |u|≤U) :
    normalizedPeriod n s L k q j η γ τ K c (lift (X^q*p τ)) G =ᶠ[𝓝 u]
      upperReadout n s L k q j η γ p τ := by
  have rad : ∀ᶠ v in 𝓝 u, |v| < U+1 :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by linarith : |u|<U+1)
  filter_upwards [rad] with v hv
  have loc := rangeInput v hv.le
  have eqn := roots.residue_sum hK ht hj hv.le ⟨loc.1.le,loc.2.le⟩ L (lift (X^q*p τ)) G c inv
  unfold upperReadout normalizedPeriod ordinaryResidue
  rw [eqn,div_ofReal_re,re_sum,mul_div_mul_left _ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero)]

theorem admissible_orders {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let k := A.k.toNat
    0<n ∧ 0<rule.order ∧ (∑ i ∈ range n, multiplicity n rule.order k i) ≤
      numeratorDegree n rule.order A.qStar.toNat-k := by
  let A := Allocation.parameters D m r rule
  have tests := of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  obtain ⟨_,_,_,_,hn,_,hq,_⟩ := tests
  change 2 ≤ A.n at hn
  change A.k ≤ A.q-A.n at hq
  have nonneg : 0≤A.k := by dsimp [A,Allocation.parameters]; split <;> omega
  have star : A.q≤A.qStar := by dsimp [A,Allocation.parameters]; split <;> omega
  have room : A.n.toNat+A.k.toNat≤A.qStar.toNat := by omega
  exact ⟨by change 0<A.n.toNat; omega,by cases rule <;> decide,
    (multiplicity_budget ..).trans (monomial_budget room)⟩

/-- The actual, rational specialization of the C¹ limit (4.2). All
windows, both endpoints, the zero input configuration, the exact degree
saving, and the two approximation inequalities use the same witnesses.
The positive τ threshold can subsequently be decreased. -/
theorem admissible_weighted_period {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) (U : ℝ) (hU : 0≤U)
    (W : ℝ → ℕ → ℝ → ℝ) (smoothW : ∀ η j, ContDiff ℝ 1 (W η j)) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let s := A.s.toNat
    let k := A.k.toNat
    let L := rule.order
    let Q := numeratorDegree n L A.qStar.toNat
    ∃ η₀ > (0:ℝ), ∀ η : ℚ, (η:ℝ) ∈ Set.Ioo 0 η₀ →
      (∀ j≤n, ∀ u : ℝ, |u|≤U+1 → windowInput n j η u ∈ Set.Ioo 0 (1/2:ℝ)) ∧
      (∀ j l, j<l → l≤n → ∀ u v : ℝ, |u|≤U+1 → |v|≤U+1 →
        windowInput n j η u < windowInput n l η v) ∧
      ∃ γ₀ > (0:ℝ), ∀ γ : ℚ, (γ:ℝ) ∈ Set.Ioo 0 γ₀ →
      ∃ K : ℚ, 0<K ∧ ∀ ε > (0:ℝ), ∃ τ₀ > (0:ℝ), ∀ τ : ℚ, (τ:ℝ) ∈ Set.Ioo 0 τ₀ →
      ∃ (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]),
        (τ:ℝ)<1 ∧ WindowRoots n s η γ τ (U+1) K ∧ R.Monic ∧ R.natDegree=Q ∧
        (A.correction=0 → R=X^Q ∧ c=0) ∧
        (∀ i<n, (R.map (Rat.castHom ℝ)).eval (fixedNode n τ i) ≠ 0) ∧
        let Gc := G.map CoefficientFields.gaussianRationals.subtype
        let Rr := R.map (Rat.castHom ℝ)
        let V := lastCoefficient n s L η γ τ Rr Gc c
        lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*Gc-1 ∧
        V≠0 ∧ V.natDegree+1+k+A.correction.toNat=2*n ∧ (V.natDegree:ℤ)+1≤A.last ∧
        ∀ j≤n, ∀ u : ℝ, |u|≤U →
          let f := normalizedPeriod n s L k (Q-k) j η γ τ K c (lift Rr) Gc
          let g := windowModel n L k (Q-k) j η
          ContDiffAt ℝ 1 f u ∧
          dist (W η j u*g u) (W η j u*f u) < ε ∧
          dist (deriv (fun v => W η j v*g v) u) (deriv (fun v => W η j v*f v) u) < ε := by
  let A := Allocation.parameters D m r rule
  let n := A.n.toNat
  let s := A.s.toNat
  let k := A.k.toNat
  let L := rule.order
  let Q := numeratorDegree n L A.qStar.toNat
  obtain ⟨hn,hL,budget⟩ := admissible_orders ok
  obtain ⟨a,ha,alg⟩ := admissible_degree_family ok
  obtain ⟨b,hb,geom⟩ := pole_windows n (admissible_tail_positive ok) (U+1) (by linarith)
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro η hη
  obtain ⟨inputs,ordered,width,hwidth,windows⟩ := geom η ⟨hη.1,hη.2.trans_le (min_le_right ..)⟩
  refine ⟨inputs,ordered,width,hwidth,?_⟩
  intro γ hγ
  obtain ⟨p,profile,algScale,positive,coeffs⟩ := alg η ⟨hη.1,hη.2.trans_le (min_le_left ..)⟩ γ
  obtain ⟨K,Kpos,c0,hc0,roots⟩ := windows γ hγ
  refine ⟨K,Kpos,?_⟩
  intro ε hε
  have conv := all_weighted_residue_C1 (s := s) hn hL budget hη.1 γ profile (W η) (smoothW η) U hε
  obtain ⟨d,hd,est⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp conv
  refine ⟨min 1 (min algScale (min c0 d)),lt_min zero_lt_one (lt_min positive (lt_min hc0 hd)),?_⟩
  intro τ hτ
  obtain ⟨one,rest⟩ := lt_min_iff.mp hτ.2
  obtain ⟨small,rest⟩ := lt_min_iff.mp rest
  obtain ⟨geometry,accuracy⟩ := lt_min_iff.mp rest
  obtain ⟨R,c,G,mapR,mon,degree,raw,nodes,inv,nz,deg,cap⟩ := coeffs τ ⟨hτ.1,small⟩
  have root := roots τ ⟨hτ.1,geometry⟩
  refine ⟨R,c,G,one,root,mon,degree,raw,nodes,inv,nz,deg,cap,?_⟩
  intro j hj u hu
  have eqn := root.normalized_germ (k := k) (q := Q-k) Kpos ⟨hτ.1,one⟩ hj (inputs j hj) p _
    (c:ℝ) inv hu
  dsimp only
  rw [mapR]
  have smooth := (root.period_C1 Kpos ⟨hτ.1,one⟩ hj (by linarith : |u|<U+1)
    (fun v hv => let hv' := inputs j hj v hv; ⟨hv'.1.le,hv'.2.le⟩)
    L (lift (X^(Q-k)*p τ)) _ c inv).1
  refine ⟨smooth.div_const _,?_⟩
  have weighted : (fun v => W η j v*normalizedPeriod n s L k (Q-k) j η γ τ K c
      (lift (X^(Q-k)*p τ)) (G.map CoefficientFields.gaussianRationals.subtype) v) =ᶠ[𝓝 u]
      fun v => W η j v*upperReadout n s L k (Q-k) j η γ p τ v :=
    (Filter.EventuallyEq.rfl (f := W η j)).mul eqn
  rw [eqn.eq_of_nhds,weighted.deriv_eq]
  exact est ⟨hτ.1,accuracy⟩ j hj u hu

/-- Unweighted formulation of the actual C¹ residue limit for every row. -/
theorem admissible_dominant_period {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) (U : ℝ) (hU : 0≤U) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let s := A.s.toNat
    let k := A.k.toNat
    let L := rule.order
    let Q := numeratorDegree n L A.qStar.toNat
    ∃ η₀ > (0:ℝ), ∀ η : ℚ, (η:ℝ) ∈ Set.Ioo 0 η₀ →
      ∃ γ₀ > (0:ℝ), ∀ γ : ℚ, (γ:ℝ) ∈ Set.Ioo 0 γ₀ →
      ∃ K : ℚ, 0<K ∧ ∀ ε > (0:ℝ), ∃ τ₀ > (0:ℝ), ∀ τ : ℚ, (τ:ℝ) ∈ Set.Ioo 0 τ₀ →
      ∃ (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]),
        (τ:ℝ)<1 ∧ WindowRoots n s η γ τ (U+1) K ∧ R.Monic ∧ R.natDegree=Q ∧
        (A.correction=0 → R=X^Q ∧ c=0) ∧
        (∀ i<n, (R.map (Rat.castHom ℝ)).eval (fixedNode n τ i) ≠ 0) ∧
        let Gc := G.map CoefficientFields.gaussianRationals.subtype
        let Rr := R.map (Rat.castHom ℝ)
        let V := lastCoefficient n s L η γ τ Rr Gc c
        lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*Gc-1 ∧
        V≠0 ∧ V.natDegree+1+k+A.correction.toNat=2*n ∧ (V.natDegree:ℤ)+1≤A.last ∧
        ∀ j≤n, ∀ u : ℝ, |u|≤U →
          let f := normalizedPeriod n s L k (Q-k) j η γ τ K c (lift Rr) Gc
          let g := windowModel n L k (Q-k) j η
          dist (g u) (f u) < ε ∧ dist (deriv g u) (deriv f u) < ε := by
  obtain ⟨a,ha,heights⟩ := admissible_weighted_period ok U hU (fun _ _ _ => 1) (fun _ _ => contDiff_const)
  refine ⟨a,ha,?_⟩
  intro η hη
  obtain ⟨_,_,b,hb,widths⟩ := heights η hη
  refine ⟨b,hb,?_⟩
  intro γ hγ
  obtain ⟨K,hK,errors⟩ := widths γ hγ
  refine ⟨K,hK,?_⟩
  intro ε hε
  obtain ⟨d,hd,scales⟩ := errors ε hε
  refine ⟨d,hd,?_⟩
  intro τ hτ
  obtain ⟨R,c,G,one,roots,mon,degree,raw,nodes,inv,nz,deg,cap,est⟩ := scales τ hτ
  refine ⟨R,c,G,one,roots,mon,degree,raw,nodes,inv,nz,deg,cap,?_⟩
  intro j hj u hu
  simpa only [one_mul] using (est j hj u hu).2

end Waterdrop.Pencil
