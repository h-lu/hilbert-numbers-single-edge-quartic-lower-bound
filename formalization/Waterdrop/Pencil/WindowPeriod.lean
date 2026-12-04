module

public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Waterdrop.Algebra.SpecializedJet
public import Waterdrop.Pencil.AdmissiblePoles
public import Waterdrop.Pencil.ResiduePeriod

/-! From the actual Hermite-regularized contour integral to exactly the
active moving residues on each window, for the same rational parameters. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Complex Set ResidueWeights
open scoped Polynomial Topology

def nodePolynomial (n : ℕ) (τ : ℝ) : ℂ[X] := nodal (Finset.range n) (fun i => (fixedNode n τ i : ℂ))

def activeLabels (n j : ℕ) := (Finset.range n).filter (fun i => i+1 ∉ Allocation.marked n ∧ i≤j)

/-- Coefficient of the original complex differential (3.1). -/
def periodForm (n s L : ℕ) (η γ τ t c : ℝ) (R G : ℂ[X]) (w : ℂ) : ℂ :=
  let B := lift (fixedDivisor n L τ)
  let p := pencilAt n s η γ τ t
  let j := (HermiteJet.jet B (nodePolynomial n τ) G R L).eval (C (t:ℂ))
  R.eval w/(B.eval w*p.eval w) - j.eval w/B.eval w +
    I*((c*t^(L-1):ℝ):ℂ)*(p.derivative.eval w/p.eval w)

/-- J(t) from (3.1), integrated along the actual parametrization (2.1). -/
def imaginaryPeriod (n s L : ℕ) (η γ τ K t c : ℝ) (R G : ℂ[X]) : ℝ :=
  (contourIntegral K (periodForm n s L η γ τ t c R G)).im

def movingResidue (n s L i : ℕ) (η γ τ t : ℝ) (R : ℂ[X]) : ℂ :=
  let B := lift (fixedDivisor n L τ)
  let w := movingPole n s i η γ τ t
  R.eval w / (B.eval w*(pencilAt n s η γ τ t).derivative.eval w)

theorem pencilAt_eq_linear (n s : ℕ) (η γ τ t : ℝ) :
    pencilAt n s η γ τ t = fixedPoly n s η γ τ - C (t:ℂ)*nodePolynomial n τ := by
  simp [pencilAt,fixedPoly,pencilPoly,nodePolynomial,fixedNode,SeparatedMoments.node]

theorem fixedDivisor_eq (n L : ℕ) (τ : ℝ) : lift (fixedDivisor n L τ) =
    nodePolynomial n τ ^ L * nodal (markedNodes n) (fun i => (fixedNode n τ i : ℂ)) := by
  simp only [fixedDivisor,ResidueWeights.lift,Polynomial.map_mul,Polynomial.map_pow]
  rw [show (nodal (Finset.range n) (fixedNode n τ)).map ofRealHom = _ from lift_nodal _ _,
    show (nodal (markedNodes n) (fixedNode n τ)).map ofRealHom = _ from lift_nodal _ _]
  rfl

theorem fixedDivisor_dvd_power (n L : ℕ) (τ : ℝ) :
    lift (fixedDivisor n L τ) ∣ nodePolynomial n τ ^ (L+1) := by
  rw [fixedDivisor_eq,pow_succ]
  exact mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset (markedNodes n) (Finset.range n) _
    (Finset.filter_subset ..))

private theorem fixedDivisor_regular (n L : ℕ) (τ : ℝ) {w : ℂ}
    (away : ∀ i<n, w ≠ (fixedNode n τ i:ℂ)) : (lift (fixedDivisor n L τ)).eval w ≠ 0 := by
  rw [fixedDivisor_eq,eval_mul,eval_pow]
  exact mul_ne_zero (pow_ne_zero _ (eval_nodal_not_at_node (fun i h => away i (Finset.mem_range.mp h))))
    (eval_nodal_not_at_node (fun i h => away i (Finset.mem_range.mp (Finset.mem_filter.mp h).1)))

theorem fixedDivisor_contour (n L : ℕ) {τ : ℝ} (scale : τ ∈ Ioo 0 1) (K x : ℝ) :
    (lift (fixedDivisor n L τ)).eval (contour K x) ≠ 0 := by
  apply fixedDivisor_regular
  intro i _ eq
  have y := congrArg im eq
  rw [(contour_coordinates K x).2,ofReal_im] at y
  have sq : 1-x^2 = 0 := by linarith
  have r := congrArg re eq
  rw [(contour_coordinates K x).1,ofReal_re,sq,mul_zero] at r
  exact (fixedNode_distinct n scale).2 i r.symm

/-- The exact (3.1) period on each real input, with the original polynomial
and its spatial derivative in every residue. -/
theorem WindowRoots.residue_sum {n s : ℕ} {η γ τ U : ℝ} {K : ℚ} (roots : WindowRoots n s η γ τ U K)
    (positive : 0<K) (scale : τ ∈ Ioo 0 1) {j : ℕ} (hj : j≤n) {u : ℝ} (hu : |u|≤U)
    (ht : windowInput n j η u ∈ Icc 0 (1/2:ℝ)) (L : ℕ) (R G : ℂ[X]) (c : ℝ)
    (inv : lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*G-1) :
    let t := windowInput n j η u
    imaginaryPeriod n s L η γ τ K t c R G =
      2*Real.pi*∑ i ∈ activeLabels n j, (movingResidue n s L i η γ τ t R).re := by
  classical
  let t := windowInput n j η u
  let p := pencilAt n s η γ τ t
  let B := lift (fixedDivisor n L τ)
  let A := nodePolynomial n τ
  let w := fun i => movingPole n s i η γ τ t
  let J := (HermiteJet.jet B A G R L).eval (C (t:ℂ))
  have regular := roots.root_location hj hu ht
  have nz : p ≠ 0 := by
    intro bad
    have hit : p.IsRoot 0 := by simp [bad,IsRoot.def]
    have slope : p.derivative.eval 0 ≠ 0 := (regular 0 hit).1
    simp [bad] at slope
  have pow : B ∣ A^(L+1) := fixedDivisor_dvd_power n L τ
  have clear : B ∣ R-p*J := by
    rw [show p = fixedPoly n s η γ τ - C (t:ℂ)*A from pencilAt_eq_linear ..]
    exact HermiteJet.specialized_divisibility R L (t:ℂ) inv pow
  have avoid (x : ℝ) : B.eval (contour K x) ≠ 0 := fixedDivisor_contour n L scale K x
  have inReg (z : ℂ) (hz : z ∈ interiorRoots K p) : B.eval z ≠ 0 := by
    have upper : z ∈ teardropInterior K := (Finset.mem_filter.mp hz).2
    apply fixedDivisor_regular
    intro i _ eq
    exact upper.1.1.ne' ((congrArg im eq).trans (ofReal_im _))
  have period := corrected_period (K := (K:ℝ)) (by exact_mod_cast positive) p B R J (c*t^(L-1))
    nz (fun z hz => (regular z hz).1) (fun z hz => (regular z hz).2) clear (fun x _ => avoid x) inReg
  have labels : interiorRoots K p = (activeLabels n j).image w := by
    ext z
    simp only [interiorRoots,Finset.mem_filter,Multiset.mem_toFinset,mem_roots nz,
      Finset.mem_image,activeLabels,Finset.mem_range]
    have enclosed : p.IsRoot z ∧ z ∈ teardropInterior K ↔
        ∃ i<n, i+1 ∉ Allocation.marked n ∧ i≤j ∧ w i=z := roots.enclosed j hj u hu z
    rw [enclosed]
    constructor
    · rintro ⟨i,hi,a,ij,eq⟩
      exact ⟨i,⟨hi,a,ij⟩,eq⟩
    · rintro ⟨i,⟨hi,a,ij⟩,eq⟩
      exact ⟨i,hi,a,ij,eq⟩
  have inj : Set.InjOn w (activeLabels n j) := (roots.configuration t ht).distinct.mono
    (fun _ hi => (Finset.mem_filter.mp hi).1)
  rw [labels,Finset.sum_image inj] at period
  exact period


/-- On an open input window the equality of periods is an equality of
germs. Both the actual period and its residue expression are C¹ there. -/
theorem WindowRoots.period_C1_germ {n s : ℕ} {η γ τ U : ℝ} {K : ℚ} (roots : WindowRoots n s η γ τ U K)
    (positive : 0<K) (scale : τ ∈ Ioo 0 1) {j : ℕ} (hj : j≤n) {u : ℝ} (hu : |u|<U)
    (near : ∀ᶠ v in 𝓝 u, windowInput n j η v ∈ Icc 0 (1/2:ℝ))
    (L : ℕ) (R G : ℂ[X]) (c : ℝ) (inv : lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*G-1) :
    let g := windowInput n j η
    let period := fun v => imaginaryPeriod n s L η γ τ K (g v) c R G
    let residues := fun v => 2*Real.pi*∑ i ∈ activeLabels n j, (movingResidue n s L i η γ τ (g v) R).re
    ContDiffAt ℝ 1 period u ∧ deriv period u = deriv residues u := by
  let g := windowInput n j η
  let B := lift (fixedDivisor n L τ)
  let t := g u
  let C := roots.configuration t near.self_of_nhds
  let w := fun i v => movingPole n s i η γ τ (g v)
  have gs : ContDiff ℝ 1 g := by change ContDiff ℝ 1 (fun x => center n j + η*height n j*x); fun_prop
  have compose (i : ℕ) (hi : i<n) : ContDiffAt ℝ 1 (w i) u := by
    apply contDiffAt_const.mul
    exact (C.moving_smooth i hi).comp (f := fun x => (τ,g x)) u (contDiffAt_const.prodMk gs.contDiffAt)
  have evalSmooth (q : ℂ[X]) : ContDiff ℝ 1 q.eval := by
    have h : ContDiff ℂ 1 q.eval := by simpa only [coe_aeval_eq_eval] using! q.contDiff_aeval (𝕜 := ℂ) 1
    exact h.restrict_scalars ℝ
  have speeds (i : ℕ) (hi : i ∈ activeLabels n j) :
      ContDiffAt ℝ 1 (fun v => (movingResidue n s L i η γ τ (g v) R).re) u := by
    obtain ⟨idx,act⟩ := Finset.mem_filter.mp hi
    have hn := Finset.mem_range.mp idx
    have ws := compose i hn
    have evalAt (q : ℂ[X]) : ContDiffAt ℝ 1 (fun v => q.eval (w i v)) u := (evalSmooth q).contDiffAt.comp u ws
    have node := roots.location j hj u hu.le i hn
    dsimp only at node
    rw [ite_eq_left act] at node
    have bv : B.eval (w i u) ≠ 0 := fixedDivisor_regular n L τ (fun k _ eq =>
      node.1.1.ne' ((congrArg im eq).trans (ofReal_im _)))
    have slope : ContDiffAt ℝ 1 (fun v => (pencilAt n s η γ τ (g v)).derivative.eval (w i v)) u := by
      simp only [pencilAt_eq_linear,derivative_sub,derivative_C_mul,eval_sub,eval_mul,eval_C]
      exact (evalAt _).sub (((ofRealCLM.contDiff.comp gs).contDiffAt).mul (evalAt _))
    have complexRes : ContDiffAt ℝ 1 (fun v => movingResidue n s L i η γ τ (g v) R) u := by
      simp only [movingResidue,div_eq_mul_inv]
      exact (evalAt R).mul (((evalAt B).mul slope).inv (mul_ne_zero bv (C.moving_simple i hn).2))
    exact reCLM.contDiff.contDiffAt.comp u complexRes
  have eq : (fun v => imaginaryPeriod n s L η γ τ K (g v) c R G) =ᶠ[𝓝 u]
      (fun v => 2*Real.pi*∑ i ∈ activeLabels n j, (movingResidue n s L i η γ τ (g v) R).re) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hu,near] with v hv ht
    exact roots.residue_sum positive scale hj hv.le ht L R G c inv
  have smooth : ContDiffAt ℝ 1 (fun v => 2*Real.pi*∑ i ∈ activeLabels n j, (movingResidue n s L i η γ τ (g v) R).re) u :=
    contDiffAt_const.mul (ContDiffAt.sum speeds)
  exact ⟨smooth.congr_of_eventuallyEq eq,eq.deriv_eq⟩

theorem WindowRoots.period_C1 {n s : ℕ} {η γ τ U : ℝ} {K : ℚ} (roots : WindowRoots n s η γ τ U K)
    (positive : 0<K) (scale : τ ∈ Ioo 0 1) {j : ℕ} (hj : j≤n) {u : ℝ} (hu : |u|<U)
    (range : ∀ v : ℝ, |v|≤U → windowInput n j η v ∈ Icc 0 (1/2:ℝ))
    (L : ℕ) (R G : ℂ[X]) (c : ℝ) (inv : lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*G-1) :
    let g := windowInput n j η
    let period := fun v => imaginaryPeriod n s L η γ τ K (g v) c R G
    let residues := fun v => 2*Real.pi*∑ i ∈ activeLabels n j, (movingResidue n s L i η γ τ (g v) R).re
    ContDiffAt ℝ 1 period u ∧ deriv period u = deriv residues u := by
  apply roots.period_C1_germ positive scale hj hu _ L R G c inv
  filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hu] with v hv
  exact range v hv.le

/-- For every admissible row one common rational pencil and correction give
(3.6) and the actual period formula on all real input windows. The scale
may also satisfy any previously prescribed positive upper bound. -/
theorem admissible_residue_period {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) (U : ℝ) (hU : 0≤U) {bound : ℝ} (hbound : 0<bound) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let s := A.s.toNat
    let L := rule.order
    ∃ (η γ K τ : ℚ) (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]),
      0<η ∧ 0<γ ∧ 0<K ∧ (τ:ℝ) ∈ Ioo 0 (min 1 bound) ∧ WindowRoots n s η γ τ U K ∧
      R.Monic ∧ R.natDegree = numeratorDegree n L A.qStar.toNat ∧
      (A.correction=0 → R=X^(numeratorDegree n L A.qStar.toNat) ∧ c=0) ∧
      (∀ i<n, (R.map (Rat.castHom ℝ)).eval (fixedNode n τ i) ≠ 0) ∧
      let Gc := G.map CoefficientFields.gaussianRationals.subtype
      let Rr := R.map (Rat.castHom ℝ)
      let V := lastCoefficient n s L η γ τ Rr Gc c
      lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ * Gc-1 ∧
      V ≠ 0 ∧ V.natDegree+1+A.k.toNat+A.correction.toNat=2*n ∧ (V.natDegree:ℤ)+1≤A.last ∧
      ∀ j≤n, ∀ u : ℝ, |u|≤U →
        let t := windowInput n j η u
        imaginaryPeriod n s L η γ τ K t c (lift Rr) Gc =
          2*Real.pi*∑ i ∈ activeLabels n j, (movingResidue n s L i η γ τ t (lift Rr)).re := by
  obtain ⟨a,ha,heights⟩ := admissible_pole_windows ok U hU
  obtain ⟨η,ηpos,ηsmall⟩ := exists_rat_btwn ha
  obtain ⟨range,_,b,hb,widths⟩ := heights η ⟨ηpos,ηsmall⟩
  obtain ⟨γ,γpos,γsmall⟩ := exists_rat_btwn hb
  obtain ⟨K,Kpos,d,hd,scales⟩ := widths γ ⟨γpos,γsmall⟩
  obtain ⟨τ,τpos,τsmall⟩ := exists_rat_btwn (lt_min hd hbound)
  obtain ⟨one,roots,R,c,G,mon,degree,raw,nodes,inv,nz,deg,cap⟩ := scales τ ⟨τpos,(lt_min_iff.mp τsmall).1⟩
  refine ⟨η,γ,K,τ,R,c,G,by exact_mod_cast ηpos,by exact_mod_cast γpos,Kpos,
    ⟨τpos,lt_min one (lt_min_iff.mp τsmall).2⟩,roots,mon,degree,raw,nodes,inv,nz,deg,cap,?_⟩
  intro j hj u hu
  have ht := range j hj u hu
  exact roots.residue_sum Kpos ⟨τpos,one⟩ hj hu ⟨ht.1.le,ht.2.le⟩ _ _ _ c inv

end Waterdrop.Pencil
