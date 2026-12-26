module

public import PlanarDynamics.FirstReturn
public import Paper.Analysis.SmoothODEDependence
public import Paper.Analysis.FiniteSimpleZeroStability
public import Paper.Geometry.C1FirstReturnCycle

-- Adapted for Lean 4.36 module visibility. See vendor/PROVENANCE.md.

@[expose] public section

/-! From a compact reference solution of a parameterized polynomial or smooth
field to actual nearby solution paths with genuine transverse first returns.
The initial section label and the field parameter may both vary. -/

namespace QuarticCompanion

open Set Filter PlanarDynamics
open scoped ContDiff Topology

/-- Construct the whole first-return flight from an autonomous vector field
and one reference solution. Transversality is tested against the vector field
at the two reference endpoints. The open time strip extends past the return.
Every nearby cut path solves the ODE on its own closed return interval. -/
theorem exists_firstReturn_of_reference_solution
    {A B X : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (F : A → X → X) (hF : ContDiff ℝ ∞ (fun z : A × X => F z.1 z.2))
    (init : B → X)
    (S : Set X) (height : X → ℝ) (hheight : ContDiff ℝ 1 height)
    (hsection : ∀ x ∈ S, height x = 0)
    (a₀ : A) (b₀ : B) (hinit : ContDiffAt ℝ 1 init b₀) (T : ℝ) (hT : 0 < T) (γ : ℝ → X)
    (hc : ContinuousOn γ (Icc 0 T))
    (hγode : ∀ t ∈ Ioo 0 T, HasDerivAt γ (F a₀ (γ t)) t)
    (hγinit : γ 0 = init b₀) (hstart : ∀ᶠ b in 𝓝 b₀, init b ∈ S)
    (hend : γ T ∈ S) (hchart : ∀ᶠ x in 𝓝 (γ T), height x = 0 → x ∈ S)
    (hdepart : fderiv ℝ height (γ 0) (F a₀ (γ 0)) ≠ 0)
    (harrive : fderiv ℝ height (γ T) (F a₀ (γ T)) ≠ 0)
    (havoid : ∀ t ∈ Ioo 0 T, γ t ∉ closure S) :
    ∃ (U : Set (A × B)) (η : ℝ) (φ : (A × B) × ℝ → X) (τ : A × B → ℝ),
      IsOpen U ∧ (a₀, b₀) ∈ U ∧ 0 < η ∧ τ (a₀, b₀) = T ∧
      ContDiffOn ℝ 1 φ (U ×ˢ Ioo (-η) (T + η)) ∧
      ContDiffOn ℝ 1 τ U ∧ ContDiffOn ℝ 1 (fun q => φ (q, τ q)) U ∧
      (∀ t ∈ Icc 0 T, φ ((a₀, b₀), t) = γ t) ∧
      ∀ q ∈ U, φ (q, 0) = init q.2 ∧ τ q < T + η ∧
        (∀ t ∈ Ioo (-η) (T + η), HasDerivAt (fun s => φ (q, s)) (F q.1 (φ (q, t))) t) ∧
        IsIntegralCurveOn (fun s => φ (q, s)) (fun _ => F q.1) (Icc 0 (τ q)) ∧
        IsFirstReturn (fun s => φ (q, s)) S (τ q) := by
  let q₀ : A × B := (a₀, b₀)
  have hv : ContDiffOn ℝ ∞ (fun z : A × ℝ × X => F z.1 z.2.2) univ :=
    (hF.comp (contDiff_fst.prodMk contDiff_snd.snd)).contDiffOn
  obtain ⟨η, W, Φ, hη, hW, hbase, _, hsm, hi, _, hode, href, _⟩ :=
    Hilbert16.smoothODEDependence univ (fun a _ x => F a x) isOpen_univ hv
      0 T 0 a₀ γ hT.le ⟨le_rfl, hT.le⟩ hc hγode (fun _ _ => mem_univ _)
  let J := Ioo (-η) (T + η)
  let data : A × B → A × ℝ × X := fun q => (q.1, 0, init q.2)
  have hdata : ContDiffAt ℝ 1 data q₀ :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk (hinit.comp _ contDiffAt_snd))
  have hdbase : data q₀ ∈ W := by
    change (a₀, 0, init b₀) ∈ W
    simpa only [hγinit] using hbase
  have hnear := (hdata.eventually (by simp)).and
    (hdata.continuousAt.eventually (hW.mem_nhds hdbase))
  obtain ⟨G, hg, hG, hqG⟩ := mem_nhds_iff.mp hnear
  have hdG : ContDiffOn ℝ 1 data G := fun q hq => (hg hq).1.contDiffWithinAt
  have hGW {q : A × B} (hq : q ∈ G) : data q ∈ W := (hg hq).2
  have hcc : Icc 0 T ⊆ J := fun t ht =>
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr hη) ht.1, lt_of_le_of_lt ht.2 (lt_add_of_pos_right T hη)⟩
  let φ : (A × B) × ℝ → X := fun z => Φ (data z.1) z.2
  have hΦ : ContDiffOn ℝ 1 (fun z : (A × ℝ × X) × ℝ => Φ z.1 z.2) (W ×ˢ J) := by
    simpa only [J, zero_sub] using hsm.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hφ : ContDiffOn ℝ 1 φ (G ×ˢ J) :=
    hΦ.comp ((hdG.comp contDiffOn_fst (fun z (hz : z ∈ G ×ˢ J) => hz.1)).prodMk contDiffOn_snd)
      (fun z (hz : z ∈ G ×ˢ J) => ⟨hGW hz.1, hz.2⟩)
  have hφinit (q : A × B) (hq : q ∈ G) : φ (q, 0) = init q.2 := hi (data q) (hGW hq)
  have hφode (q : A × B) (hq : q ∈ G) (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (fun s => φ (q, s)) (F q.1 (φ (q, t))) t :=
    hode (data q) (hGW hq) t (by simpa only [zero_sub] using ht)
  have hφref (t : ℝ) (ht : t ∈ Icc 0 T) : φ (q₀, t) = γ t := by
    simpa only [φ, data, q₀, hγinit] using href t ht
  have hstrip : IsOpen (G ×ˢ J) := hG.prod isOpen_Ioo
  have hφbase (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiffAt ℝ 1 φ (q₀, t) :=
    hφ.contDiffAt (hstrip.mem_nhds ⟨hqG, hcc ht⟩)
  have hnormal (t : ℝ) (ht : t ∈ Icc 0 T) :
      deriv (fun s => height (φ (q₀, s))) t = fderiv ℝ height (γ t) (F a₀ (γ t)) := by
    have h := ((hheight.differentiable (by simp)) (φ (q₀, t))).hasFDerivAt.comp_hasDerivAt
      t (hφode q₀ hqG t (hcc ht))
    simpa only [Function.comp_def, hφref t ht, q₀] using h.deriv
  have hstart' : ∀ᶠ q in 𝓝 q₀, φ (q, 0) ∈ S := by
    filter_upwards [hG.mem_nhds hqG, continuousAt_snd.tendsto hstart] with q hq hs
    exact hφinit q hq ▸ hs
  have hTref := hφref T ⟨hT.le, le_rfl⟩
  obtain ⟨U, τ, hU, hqU, hτbase, hτ, hret, hfirst⟩ :=
    exists_contDiffOn_firstReturn φ S height q₀ T hT hφbase hheight hsection
      (hTref ▸ hchart) hstart' (hTref ▸ hend)
      (by rw [hnormal 0 ⟨le_rfl, hT.le⟩]; exact hdepart)
      (by rw [hnormal T ⟨hT.le, le_rfl⟩]; exact harrive)
      (fun t ht => hφref t ⟨ht.1.le, ht.2.le⟩ ▸ havoid t ht)
  let V := (U ∩ G) ∩ τ ⁻¹' Iio (T + η)
  have hV : IsOpen V :=
    (hτ.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hU.inter hG) isOpen_Iio
  have hqV : q₀ ∈ V := ⟨⟨hqU, hqG⟩, hτbase ▸ lt_add_of_pos_right T hη⟩
  have hVU : V ⊆ U := fun _ h => h.1.1
  have hVG : V ⊆ G := fun _ h => h.1.2
  refine ⟨V, η, φ, τ, hV, hqV, hη, hτbase, hφ.mono (Set.prod_mono hVG Subset.rfl),
    hτ.mono hVU, hret.mono hVU, hφref, ?_⟩
  intro q hq
  refine ⟨hφinit q (hVG hq), hq.2, hφode q (hVG hq), ?_, hfirst q (hVU hq)⟩
  intro t ht
  exact (hφode q (hVG hq) t
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr hη) ht.1, ht.2.trans_lt hq.2⟩).hasDerivWithinAt


/-- A smooth endpoint map and actual first hits supply the section return
coordinate by applying the signed section's inverse chart. A fixed point with
derivative different from one yields the companion's isolated hyperbolic
periodic orbit, on exactly the given one-turn path image. -/
theorem hyperbolicCycle_of_firstReturn
    (F : Hilbert16Target.PolynomialVectorField) (S : Hilbert16.SeparatrixGap.SignedSection)
    (htrans : ∀ y ∈ Ioo (-S.radius) S.radius,
      deriv S.parametrization y 0 * Hilbert16Target.fieldValue F (S.parametrization y) 1 -
      deriv S.parametrization y 1 * Hilbert16Target.fieldValue F (S.parametrization y) 0 ≠ 0)
    (U : Set ℝ) (hU : IsOpen U) (hinput : U ⊆ Ioo (-S.radius) S.radius)
    (path : ℝ → ℝ → Hilbert16Target.Plane) (τ : ℝ → ℝ)
    (hτ : ContDiffOn ℝ 1 τ U) (hend : ContDiffOn ℝ 1 (fun y => path y (τ y)) U)
    (hfirst : ∀ y ∈ U, IsFirstReturn (path y) S.image (τ y))
    (hstart : ∀ y ∈ U, path y 0 = S.parametrization y)
    (hode : ∀ y ∈ U, IsIntegralCurveOn (path y) (fun _ => Hilbert16Target.fieldValue F)
      (Icc 0 (τ y)))
    (a : ℝ) (ha : a ∈ U) (hfixed : S.coordinate (path a (τ a)) = a)
    (hmul : deriv (fun y => S.coordinate (path y (τ y))) a ≠ 1) :
    Hilbert16Target.HyperbolicLimitCycle F (path a '' Icc 0 (τ a)) := by
  let P : ℝ → ℝ := fun y => S.coordinate (path y (τ y))
  have hcoord (y : ℝ) (hy : y ∈ U) :
      P y ∈ Ioo (-S.radius) S.radius ∧ path y (τ y) = S.parametrization (P y) := by
    obtain ⟨v, hv, he⟩ := (hfirst y hy).returns
    have eqv : P y = v := by rw [show P y = S.coordinate (path y (τ y)) from rfl, ← he,
      S.left_inverse v hv]
    exact ⟨eqv ▸ hv, eqv ▸ he.symm⟩
  have hP : ContDiffOn ℝ 1 P U :=
    (S.coordinate_smooth.of_le (by simp)).comp hend fun y hy =>
      (hcoord y hy).2 ▸ S.image_in_domain (P y) (hcoord y hy).1
  apply Hilbert16.c1FirstReturnCycle F S 0 1 zero_lt_one htrans U hU P τ hP hτ path
    (fun y hy => by simpa only [zero_add, one_mul] using hinput hy)
    (fun y hy => by simpa only [zero_add, one_mul] using (hcoord y hy).1)
    (fun y hy => (hfirst y hy).positive) hode
    (by simpa only [zero_add, one_mul] using hstart)
    (fun y hy => by simpa only [zero_add, one_mul] using (hcoord y hy).2)
    (fun y hy => (hfirst y hy).avoids) a ha hfixed hmul


/-- Data on a signed section of one real polynomial vector field. The
endpoint coordinate is determined by the supplied flight and inverse chart. -/
structure IsSignedReturn (F : Hilbert16Target.PolynomialVectorField)
    (S : Hilbert16.SeparatrixGap.SignedSection) (U : Set ℝ)
    (path : ℝ → ℝ → Hilbert16Target.Plane) (τ : ℝ → ℝ) : Prop where
  open_domain : IsOpen U
  input_range : U ⊆ Ioo (-S.radius) S.radius
  transverse : ∀ y ∈ Ioo (-S.radius) S.radius,
    deriv S.parametrization y 0 * Hilbert16Target.fieldValue F (S.parametrization y) 1 -
    deriv S.parametrization y 1 * Hilbert16Target.fieldValue F (S.parametrization y) 0 ≠ 0
  time_regular : ContDiffOn ℝ 1 τ U
  endpoint_regular : ContDiffOn ℝ 1 (fun y => path y (τ y)) U
  first : ∀ y ∈ U, IsFirstReturn (path y) S.image (τ y)
  starts : ∀ y ∈ U, path y 0 = S.parametrization y
  solves : ∀ y ∈ U, IsIntegralCurveOn (path y)
    (fun _ => Hilbert16Target.fieldValue F) (Icc 0 (τ y))

/-- Coordinate fixed points of genuine returns have distinct one-turn
images if their section coordinates are distinct. -/
theorem IsSignedReturn.injective_cycle_images
    {F S U path τ} (h : IsSignedReturn F S U path τ)
    {I : Type*} (q : I → ℝ) (hq : Function.Injective q) (hU : ∀ i, q i ∈ U)
    (hfixed : ∀ i, S.coordinate (path (q i) (τ (q i))) = q i) :
    Function.Injective (fun i => path (q i) '' Icc 0 (τ (q i))) := by
  intro i j he
  have hi := h.first _ (hU i)
  have hj := h.first _ (hU j)
  have hclosed : path (q j) (τ (q j)) = path (q j) 0 := by
    obtain ⟨v, hv, heq⟩ := hj.returns
    have hval : v = q j := by
      rw [← S.left_inverse v hv, heq]
      exact hfixed j
    rw [← heq, hval, h.starts _ (hU j)]
  change path (q i) '' Icc 0 (τ (q i)) = path (q j) '' Icc 0 (τ (q j)) at he
  have him : path (q i) 0 ∈ path (q j) '' Icc 0 (τ (q j)) := by
    rw [← he]
    exact mem_image_of_mem _ (show (0 : ℝ) ∈ Icc 0 (τ (q i)) from ⟨le_rfl, hi.positive.le⟩)
  have hstart := hj.eq_start_of_mem_image hclosed hi.starts him
  rw [h.starts _ (hU i), h.starts _ (hU j)] at hstart
  apply hq
  simpa only [S.left_inverse _ (h.input_range (hU i)),
    S.left_inverse _ (h.input_range (hU j))] using congrArg S.coordinate hstart

/-- An identity on an open section interval gives the exact derivative
of the return coordinate, including the coefficient of the normalized
displacement. -/
theorem deriv_return_of_normalized {P g : ℝ → ℝ} {ε a : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (ha : a ∈ U) (hg : ContDiffOn ℝ 1 g U)
    (hP : EqOn P (fun y => y + ε * g y) U) :
    deriv P a = 1 + ε * deriv g a := by
  have hd := (hg.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)
  have heq : P =ᶠ[𝓝 a] (fun y => y + ε * g y) :=
    Filter.mem_of_superset (hU.mem_nhds ha) hP
  exact ((hasDerivAt_id a).add (hd.hasDerivAt.const_mul ε)).congr_of_eventuallyEq heq |>.deriv

/-- Simultaneous persistence for a normalized genuine first-return family on
one compact coordinate interval. Both C¹ approximation errors tend to zero
as ε tends to zero from above. One positive ε threshold yields actual
isolated hyperbolic cycles for every selected zero, with pairwise distinct
cycle images, the exact multiplier, and disjoint identifying brackets. -/
theorem finite_hyperbolicCycles_of_normalized_displacement
    (a b : ℝ) (hab : a < b) (f : ℝ → ℝ)
    (hf : ∃ U : Set ℝ, IsOpen U ∧ Icc a b ⊆ U ∧ ContDiffOn ℝ 1 f U)
    (K : ℕ) (p : Fin K → ℝ) (hp : Function.Injective p)
    (hint : ∀ i, p i ∈ Ioo a b) (hzero : ∀ i, f (p i) = 0)
    (hsimple : ∀ i, deriv f (p i) ≠ 0)
    (F : ℝ → Hilbert16Target.PolynomialVectorField) (S : Hilbert16.SeparatrixGap.SignedSection)
    (U : ℝ → Set ℝ) (path : ℝ → ℝ → ℝ → Hilbert16Target.Plane) (τ g : ℝ → ℝ → ℝ)
    (hdata : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsSignedReturn (F ε) S (U ε) (path ε) (τ ε) ∧ Icc a b ⊆ U ε ∧
      ContDiffOn ℝ 1 (g ε) (U ε) ∧
      EqOn (fun y => S.coordinate (path ε y (τ ε y))) (fun y => y + ε * g ε y) (U ε))
    (hvalue : Tendsto (fun ε => sSup ((fun y => |g ε y - f y|) '' Icc a b))
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hslope : Tendsto (fun ε => sSup ((fun y => |deriv (g ε) y - deriv f y|) '' Icc a b))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ (l r : Fin K → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      (∀ i, a < l i ∧ l i < p i ∧ p i < r i ∧ r i < b) ∧
      (∀ i j, i ≠ j → Disjoint (Icc (l i) (r i)) (Icc (l j) (r j))) ∧
      ∀ ε ∈ Ioo 0 ε₀, ∃ q : Fin K → ℝ, Function.Injective q ∧
        Function.Injective (fun i => path ε (q i) '' Icc 0 (τ ε (q i))) ∧
        ∀ i, q i ∈ Ioo (l i) (r i) ∧ g ε (q i) = 0 ∧ deriv (g ε) (q i) ≠ 0 ∧
          S.coordinate (path ε (q i) (τ ε (q i))) = q i ∧
          deriv (fun y => S.coordinate (path ε y (τ ε y))) (q i) =
            1 + ε * deriv (g ε) (q i) ∧
          Hilbert16Target.HyperbolicLimitCycle (F ε) (path ε (q i) '' Icc 0 (τ ε (q i))) := by
  obtain ⟨l, r, δ, hδ, hbr, hdisj, stable⟩ :=
    Hilbert16.finiteSimpleZeroStability a b hab f hf K p hp hint hzero hsimple
  have hall := hdata.and ((hvalue.eventually (gt_mem_nhds hδ)).and
    (hslope.eventually (gt_mem_nhds hδ)))
  obtain ⟨ε₀, hε₀, he⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hall
  refine ⟨l, r, ε₀, hε₀, hbr, hdisj, ?_⟩
  intro ε hε
  obtain ⟨⟨h, hU, hg, hP⟩, hv, hd⟩ := he hε
  obtain ⟨q, hq, hqdata⟩ :=
    stable (g ε) ⟨U ε, h.open_domain, hU, hg⟩ hv hd
  have hmem (i : Fin K) : q i ∈ U ε := hU
    ⟨((hbr i).1.trans (hqdata i).1.1).le, ((hqdata i).1.2.trans (hbr i).2.2.2).le⟩
  have hfixed (i : Fin K) : S.coordinate (path ε (q i) (τ ε (q i))) = q i := by
    simpa only [(hqdata i).2.1, mul_zero, add_zero] using hP (hmem i)
  refine ⟨q, hq, h.injective_cycle_images q hq hmem hfixed, ?_⟩
  intro i
  have hder := deriv_return_of_normalized h.open_domain (hmem i) hg hP
  have hreg : deriv (fun y => S.coordinate (path ε y (τ ε y))) (q i) ≠ 1 := by
    rw [hder]
    intro hbad
    have hh : ε * deriv (g ε) (q i) = 0 := by linarith
    exact (mul_ne_zero hε.1.ne' (hqdata i).2.2.1) hh
  refine ⟨(hqdata i).1, (hqdata i).2.1, (hqdata i).2.2.1, hfixed i, hder, ?_⟩
  exact hyperbolicCycle_of_firstReturn (F ε) S h.transverse (U ε) h.open_domain
    h.input_range (path ε) (τ ε) h.time_regular h.endpoint_regular h.first h.starts h.solves
    (q i) (hmem i) (hfixed i) hreg


/-- Values of solutions on their whole interval of existence. The default
outside existence is irrelevant on every certified compact flight. -/
noncomputable def solutionValue {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → X) (initial : X) (t : ℝ) : X :=
  open Classical in
  if h : ∃ y : ℝ → X, ContinuousOn y (uIcc 0 t) ∧ y 0 = initial ∧
      ∀ s ∈ interior (uIcc 0 t), HasDerivAt y (F (y s)) s then h.choose t else initial

theorem solutionValue_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → X) (x : X) : solutionValue F x 0 = x := by
  unfold solutionValue
  split
  next h => exact h.choose_spec.2.1
  next => rfl

/-- On every actual smooth flight the selected solution value agrees with
that flight, including both ends of the segment. -/
theorem solutionValue_eq_of_solution {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (F : X → X) (hF : ContDiff ℝ 1 F) (x : X)
    (J : Set ℝ) (hJ : OrdConnected J) (h₀ : 0 ∈ J) (γ : ℝ → X) (hx : γ 0 = x)
    (hγ : ∀ s ∈ J, HasDerivAt γ (F (γ s)) s) {t : ℝ} (ht : t ∈ J) :
    solutionValue F x t = γ t := by
  have hseg : uIcc 0 t ⊆ J := hJ.uIcc_subset h₀ ht
  have hcont : ContinuousOn γ (uIcc 0 t) :=
    fun s hs => (hγ s (hseg hs)).continuousAt.continuousWithinAt
  have hode : ∀ s ∈ interior (uIcc 0 t), HasDerivAt γ (F (γ s)) s :=
    fun s hs => hγ s (hseg (interior_subset hs))
  have hex : ∃ y : ℝ → X, ContinuousOn y (uIcc 0 t) ∧ y 0 = x ∧
      ∀ s ∈ interior (uIcc 0 t), HasDerivAt y (F (y s)) s := ⟨γ, hcont, hx, hode⟩
  rw [solutionValue, dite_eq_left hex]
  exact Hilbert16.continuousEndpointUniqueness univ F isOpen_univ hF.contDiffOn
    (uIcc 0 t) ordConnected_uIcc 0 left_mem_uIcc hex.choose γ hex.choose_spec.1 hcont
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) hex.choose_spec.2.2 hode
    (hex.choose_spec.2.1.trans hx.symm) right_mem_uIcc

/-- Data supplied by one regular reference oval of an autonomous field. -/
structure RegularReferenceSolution {A B X : Type*} [TopologicalSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : A → X → X) (init : B → X) (S : Set X) (height : X → ℝ)
    (a : A) (b : B) (T : ℝ) (γ : ℝ → X) : Prop where
  positive : 0 < T
  continuous : ContinuousOn γ (Icc 0 T)
  solves : ∀ t ∈ Ioo 0 T, HasDerivAt γ (F a (γ t)) t
  initial : γ 0 = init b
  starts : ∀ᶠ y in 𝓝 b, init y ∈ S
  ends : γ T ∈ S
  chart : ∀ᶠ x in 𝓝 (γ T), height x = 0 → x ∈ S
  normal_start : fderiv ℝ height (γ 0) (F a (γ 0)) ≠ 0
  normal_end : fderiv ℝ height (γ T) (F a (γ T)) ≠ 0
  avoids_closure : ∀ t ∈ Ioo 0 T, γ t ∉ closure S

/-- Actual ODE first returns for an entire compact family of reference
solutions, with one common neighborhood of the field parameter. The
reference times and reference solutions may be selected separately at each
initial label. The output is jointly C¹ both at every point of the moving
closed flight and in its endpoint and first-return time. -/
theorem exists_firstReturn_of_compact_reference_solutions
    {A B X : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (F : A → X → X) (hF : ContDiff ℝ ∞ (fun z : A × X => F z.1 z.2))
    (init : B → X) (S : Set X) (height : X → ℝ) (hheight : ContDiff ℝ 1 height)
    (hsection : ∀ x ∈ S, height x = 0) (a₀ : A) (K : Set B) (hK : IsCompact K)
    (hi : ∀ b ∈ K, ContDiffAt ℝ 1 init b) (T : B → ℝ) (γ : B → ℝ → X)
    (href : ∀ b ∈ K, RegularReferenceSolution F init S height a₀ b (T b) (γ b)) :
    ∃ (V : Set A) (W : Set (A × B)) (φ : (A × B) × ℝ → X) (τ : A × B → ℝ),
      IsOpen V ∧ a₀ ∈ V ∧ IsOpen W ∧ V ×ˢ K ⊆ W ∧
      ContDiffOn ℝ 1 τ W ∧ ContDiffOn ℝ 1 (fun q => φ (q, τ q)) W ∧
      (∀ b ∈ K, τ (a₀, b) = T b ∧ ∀ t ∈ Icc 0 (T b), φ ((a₀, b), t) = γ b t) ∧
      ∀ q ∈ W, φ (q, 0) = init q.2 ∧ IsFirstReturn (fun t => φ (q, t)) S (τ q) ∧
        (∀ t ∈ Icc 0 (τ q), ContDiffAt ℝ 1 φ (q, t) ∧
          HasDerivAt (fun s => φ (q, s)) (F q.1 (φ (q, t))) t) ∧
        IsIntegralCurveOn (fun s => φ (q, s)) (fun _ => F q.1) (Icc 0 (τ q)) := by
  let φ : (A × B) × ℝ → X := fun z => solutionValue (F z.1.1) (init z.1.2) z.2
  have hFi (a : A) : ContDiff ℝ 1 (F a) :=
    (hF.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  let R : (A × B) → ℝ → Prop := fun q t => ContDiffAt ℝ 1 φ (q, t) ∧
    HasDerivAt (fun s => φ (q, s)) (F q.1 (φ (q, t))) t
  have localData (b : B) (hb : b ∈ K) :
      TransverseReference φ S height (a₀, b) (T b) ∧
      (∀ t ∈ Icc 0 (T b), φ ((a₀, b), t) = γ b t) ∧
      ∀ t ∈ Icc 0 (T b), ∀ᶠ z : (A × B) × ℝ in 𝓝 ((a₀, b), t), R z.1 z.2 := by
    have d := href b hb
    obtain ⟨U, η, ψ, _, hU, hbU, hη, _, hψ, _, _, hψref, hdata⟩ :=
      exists_firstReturn_of_reference_solution F hF init S height hheight hsection a₀ b
        (hi b hb) (T b) d.positive (γ b) d.continuous d.solves d.initial d.starts d.ends
        d.chart d.normal_start d.normal_end d.avoids_closure
    let J := Ioo (-η) (T b + η)
    have hcc : Icc 0 (T b) ⊆ J := fun t ht =>
      ⟨(neg_lt_zero.mpr hη).trans_le ht.1, ht.2.trans_lt (lt_add_of_pos_right _ hη)⟩
    have hj₀ := hcc (show (0 : ℝ) ∈ Icc 0 (T b) from ⟨le_rfl, d.positive.le⟩)
    have heq {q : A × B} (hq : q ∈ U) {t : ℝ} (ht : t ∈ J) :
        φ (q, t) = ψ (q, t) := solutionValue_eq_of_solution (F q.1) (hFi _) _ J
        ordConnected_Ioo hj₀ (fun s => ψ (q, s)) (hdata q hq).1 (hdata q hq).2.2.1 ht
    have hO : IsOpen (U ×ˢ J) := hU.prod isOpen_Ioo
    have hr {q : A × B} {t : ℝ} (hq : q ∈ U) (ht : t ∈ J) : R q t := by
      have hh : φ =ᶠ[𝓝 (q, t)] ψ :=
        Filter.mem_of_superset (hO.mem_nhds ⟨hq, ht⟩) (fun _ hz => heq hz.1 hz.2)
      refine ⟨(hψ.contDiffAt (hO.mem_nhds ⟨hq, ht⟩)).congr_of_eventuallyEq hh, ?_⟩
      have htEq : (fun s => φ (q, s)) =ᶠ[𝓝 t] (fun s => ψ (q, s)) :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun _ hs => heq hq hs)
      rw [heq hq ht]
      exact ((hdata q hq).2.2.1 t ht).congr_of_eventuallyEq htEq
    have hbaseref (t : ℝ) (ht : t ∈ Icc 0 (T b)) :
        φ ((a₀, b), t) = γ b t := (heq hbU (hcc ht)).trans (hψref t ht)
    have hnormal (t : ℝ) (ht : t ∈ Icc 0 (T b)) :
        deriv (fun s => height (φ ((a₀, b), s))) t =
          fderiv ℝ height (γ b t) (F a₀ (γ b t)) := by
      have hd := ((hheight.differentiable (by simp)) (φ ((a₀, b), t))).hasFDerivAt.comp_hasDerivAt
        t (hr hbU (hcc ht)).2
      simpa only [Function.comp_def, hbaseref t ht] using hd.deriv
    have hbaset := hbaseref (T b) ⟨d.positive.le, le_rfl⟩
    refine ⟨⟨d.positive, fun t ht => (hr hbU (hcc ht)).1, hbaset ▸ d.chart,
      ?_, hbaset ▸ d.ends, ?_, ?_, fun t ht => hbaseref t ⟨ht.1.le, ht.2.le⟩ ▸ d.avoids_closure t ht⟩,
      hbaseref, ?_⟩
    · filter_upwards [continuousAt_snd.tendsto d.starts] with q hq
      change solutionValue (F q.1) (init q.2) 0 ∈ S
      rw [solutionValue_zero]
      exact hq
    · rw [hnormal 0 ⟨le_rfl, d.positive.le⟩]
      exact d.normal_start
    · rw [hnormal _ ⟨d.positive.le, le_rfl⟩]
      exact d.normal_end
    · intro t ht
      exact Filter.mem_of_superset (hO.mem_nhds ⟨hbU, hcc ht⟩) (fun _ hz => hr hz.1 hz.2)
  obtain ⟨τ, _, W, _, _, hW, hWK, hbase, hτ, hret, hfirst⟩ :=
    exists_firstReturn_compact_family φ S height a₀ K hK T hheight hsection
      (fun b hb => (localData b hb).1)
  let good : Set (A × B) := {q | ∀ t ∈ Icc 0 (τ q), R q t}
  let W' := W ∩ interior good
  have hW' : IsOpen W' := hW.inter isOpen_interior
  have hbW (b : B) (hb : b ∈ K) : (a₀, b) ∈ W :=
    hWK ⟨by assumption, hb⟩
  have hbaseW (b : B) (hb : b ∈ K) : (a₀, b) ∈ W' := by
    refine ⟨hbW b hb, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact eventually_forall_Icc_varying_time (href b hb).positive
      (hτ.continuousOn.continuousAt (hW.mem_nhds (hbW b hb))) (hbase b hb)
      (localData b hb).2.2
  have hw : ∀ᶠ a in 𝓝 a₀, ∀ b ∈ K, (a, b) ∈ W' :=
    hK.eventually_forall_of_forall_eventually (fun b hb => hW'.mem_nhds (hbaseW b hb))
  obtain ⟨V, hV, hVopen, haV⟩ := mem_nhds_iff.mp hw
  refine ⟨V, W', φ, τ, hVopen, haV, hW', fun q hq => hV hq.1 q.2 hq.2,
    hτ.mono inter_subset_left, hret.mono inter_subset_left,
    fun b hb => ⟨hbase b hb, (localData b hb).2.1⟩, ?_⟩
  intro q hq
  have hqR : ∀ t ∈ Icc 0 (τ q), R q t := interior_subset hq.2
  exact ⟨solutionValue_zero _ _, hfirst _ hq.1, hqR,
    fun t ht => (hqR t ht).2.hasDerivWithinAt⟩

/-- Smooth normalized displacements give fixed labels through the reference
zeros. One shared positive parameter interval carries distinct hyperbolic
cycle images, each of which converges in Hausdorff distance to its own
reference turn. The section domain may be disconnected. -/
theorem labeled_hyperbolicCycles_tendsto_reference
    (F : ℝ → Hilbert16Target.PolynomialVectorField) (S : Hilbert16.SeparatrixGap.SignedSection)
    (U : ℝ → Set ℝ) (φ : (ℝ × ℝ) × ℝ → Hilbert16Target.Plane) (τ g : ℝ × ℝ → ℝ)
    {I : Type*} [Finite I] (s : I → ℝ) (hs : Function.Injective s)
    (hg : ∀ i, ContDiffAt ℝ 1 g (0, s i)) (hz : ∀ i, g (0, s i) = 0)
    (hd : ∀ i, deriv (fun y => g (0, y)) (s i) ≠ 0)
    (hU : ∀ i, ∀ᶠ z : ℝ × ℝ in 𝓝 (0, s i), z.2 ∈ U z.1)
    (hτ : ∀ i, ContinuousAt τ (0, s i)) (hT : ∀ i, 0 < τ (0, s i))
    (hφ : ∀ i, ∀ t ∈ Icc 0 (τ (0, s i)), ContinuousAt φ ((0, s i), t))
    (hdata : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsSignedReturn (F ε) S (U ε) (fun y t => φ ((ε, y), t)) (fun y => τ (ε, y)) ∧
      ContDiffOn ℝ 1 (fun y => g (ε, y)) (U ε) ∧
      EqOn (fun y => S.coordinate (φ ((ε, y), τ (ε, y)))) (fun y => y + ε * g (ε, y)) (U ε)) :
    ∃ (q : I → ℝ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      (∀ i, q i 0 = s i ∧ ContDiffAt ℝ 1 (q i) 0 ∧
        Tendsto (fun ε => Metric.hausdorffDist
          ((fun t => φ ((ε, q i ε), t)) '' Icc 0 (τ (ε, q i ε)))
          ((fun t => φ ((0, s i), t)) '' Icc 0 (τ (0, s i)))) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ ε ∈ Ioo 0 ε₀, Function.Injective (fun i => q i ε) ∧
        Function.Injective (fun i => (fun t => φ ((ε, q i ε), t)) '' Icc 0 (τ (ε, q i ε))) ∧
        ∀ i, S.coordinate (φ ((ε, q i ε), τ (ε, q i ε))) = q i ε ∧
          deriv (fun y => S.coordinate (φ ((ε, y), τ (ε, y)))) (q i ε) =
            1 + ε * deriv (fun y => g (ε, y)) (q i ε) ∧
          Hilbert16Target.HyperbolicLimitCycle (F ε)
            ((fun t => φ ((ε, q i ε), t)) '' Icc 0 (τ (ε, q i ε))) := by
  obtain ⟨V, q, hV, h0, hq, hi, hsimple⟩ :=
    exists_contDiffOn_simpleZero_branches g 0 s hs hg hz hd
  have hqAt (i : I) : ContDiffAt ℝ 1 (q i) 0 :=
    (hq i).2.contDiffAt (hV.mem_nhds h0)
  have hgraph (i : I) : Tendsto (fun ε => (ε, q i ε)) (𝓝 0) (𝓝 (0, s i)) := by
    simpa only [id_eq, (hq i).1] using (continuousAt_id.prodMk (hqAt i).continuousAt).tendsto
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, q i ε ∈ U ε :=
    eventually_all.2 fun i => hgraph i (hU i)
  have good := hdata.and ((hall.and (hV.mem_nhds h0)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε₀, hε₀, he⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp good
  refine ⟨q, ε₀, hε₀, ?_, ?_⟩
  · intro i
    have hlim := tendsto_hausdorffDist_flightImages φ τ (0, s i) (hT i) (hτ i) (hφ i)
    exact ⟨(hq i).1, hqAt i, (hlim.comp (hgraph i)).mono_left nhdsWithin_le_nhds⟩
  · intro ε hε
    obtain ⟨⟨h, hgU, hP⟩, hqU, hεV⟩ := he hε
    have fixed (i : I) : S.coordinate (φ ((ε, q i ε), τ (ε, q i ε))) = q i ε := by
      simpa only [(hsimple ε hεV i).1, mul_zero, add_zero] using hP (hqU i)
    refine ⟨hi ε hεV, h.injective_cycle_images _ (hi ε hεV) hqU fixed, ?_⟩
    intro i
    have hder := deriv_return_of_normalized h.open_domain (hqU i) hgU hP
    have hreg : deriv (fun y => S.coordinate (φ ((ε, y), τ (ε, y)))) (q i ε) ≠ 1 := by
      rw [hder]
      intro hbad
      have hh : ε * deriv (fun y => g (ε, y)) (q i ε) = 0 := by linarith
      exact (mul_ne_zero hε.1.ne' (hsimple ε hεV i).2) hh
    exact ⟨fixed i, hder, hyperbolicCycle_of_firstReturn (F ε) S h.transverse
      (U ε) h.open_domain h.input_range _ _ h.time_regular h.endpoint_regular
      h.first h.starts h.solves (q i ε) (hqU i) (fixed i) hreg⟩

end QuarticCompanion

set_option format.width 180

#print axioms QuarticCompanion.exists_firstReturn_of_reference_solution
#print axioms QuarticCompanion.hyperbolicCycle_of_firstReturn
#print axioms QuarticCompanion.IsSignedReturn.injective_cycle_images
#print axioms QuarticCompanion.deriv_return_of_normalized
#print axioms QuarticCompanion.finite_hyperbolicCycles_of_normalized_displacement
#print axioms QuarticCompanion.solutionValue_zero
#print axioms QuarticCompanion.solutionValue_eq_of_solution
#print axioms QuarticCompanion.exists_firstReturn_of_compact_reference_solutions
#print axioms QuarticCompanion.labeled_hyperbolicCycles_tendsto_reference
