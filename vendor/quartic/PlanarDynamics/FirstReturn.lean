module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Transverse first returns of a parameterized flight. The flight may be
restricted to a neighborhood of one compact reference arc. All time exclusions
in the conclusion concern the actual section in the state space. -/

@[expose] public section

namespace PlanarDynamics

open Set Filter
open scoped Topology ContDiff

/-- A first positive hit of a section by a path that starts on the section. -/
structure IsFirstReturn {X : Type*} (path : ℝ → X) (sectionSet : Set X) (time : ℝ) : Prop where
  positive : 0 < time
  starts : path 0 ∈ sectionSet
  returns : path time ∈ sectionSet
  avoids : ∀ t ∈ Ioo 0 time, path t ∉ sectionSet

theorem IsFirstReturn.isLeast {X : Type*} {path : ℝ → X} {S : Set X} {T : ℝ}
    (h : IsFirstReturn path S T) : IsLeast {t | 0 < t ∧ path t ∈ S} T := by
  refine ⟨⟨h.positive, h.returns⟩, ?_⟩
  intro t ht
  exact le_of_not_gt fun hlt => h.avoids t ⟨ht.1, hlt⟩ ht.2

/-- For a closed first-return flight the only section point on the complete
one-turn image is the initial state. This distinguishes different cycles
from their section coordinates. -/
theorem IsFirstReturn.eq_start_of_mem_image {Y : Type*} {path : ℝ → Y} {S : Set Y}
    {T : ℝ} (h : IsFirstReturn path S T) (hclosed : path T = path 0)
    {x : Y} (hx : x ∈ S) (him : x ∈ path '' Icc 0 T) : x = path 0 := by
  obtain ⟨t, ht, rfl⟩ := him
  rcases ht.1.eq_or_lt with h₀ | h₀
  · rw [← h₀]
  rcases ht.2.lt_or_eq with h₁ | h₁
  · exact (h.avoids t ⟨h₀, h₁⟩ hx).elim
  · rwa [h₁]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- A transverse zero of a scalar time test has a unique local C¹ time branch. -/
theorem exists_contDiffAt_time_of_transverse {g : P × ℝ → ℝ} {p : P} {T : ℝ}
    (hg : ContDiffAt ℝ 1 g (p, T)) (hzero : g (p, T) = 0)
    (htrans : deriv (fun t => g (p, t)) T ≠ 0) :
    ∃ τ : P → ℝ, τ p = T ∧ ContDiffAt ℝ 1 τ p ∧
      (∀ᶠ q in 𝓝 p, g (q, τ q) = 0) ∧
      (∀ᶠ z : P × ℝ in 𝓝 (p, T), g z = 0 ↔ τ z.1 = z.2) := by
  let c := deriv (fun t => g (p, t)) T
  have hc : fderiv ℝ g (p, T) (0, 1) = c :=
    (((hg.differentiableAt (by simp)).hasFDerivAt.comp T
      (hasFDerivAt_prodMk_right p T)).hasDerivAt.deriv).symm
  have hinv : (fderiv ℝ g (p, T) ∘L ContinuousLinearMap.inr ℝ P ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c htrans), ?_⟩
    apply ContinuousLinearMap.ext
    intro u
    change u * c = fderiv ℝ g (p, T) (0, u)
    have hu : ((0 : P), u) = u • ((0 : P), (1 : ℝ)) := by simp
    rw [hu, map_smul, hc]
    rfl
  exact ⟨hg.implicitFunction (by simp) hinv, hg.implicitFunction_apply_self (by simp) hinv,
    hg.contDiffAt_implicitFunction (by simp) hinv,
    by simpa only [hzero] using hg.eventually_apply_implicitFunction (by simp) hinv,
    by simpa only [hzero] using hg.eventually_apply_eq_iff_implicitFunction (by simp) hinv⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Compact exclusion of earlier hits. Near the two endpoints only uniqueness of
the initial and final section crossing is required. The reference path must
miss the closure of the section strictly between them. -/
theorem eventually_firstReturn_of_endpoint_uniqueness
    {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    {φ : Q × ℝ → Y} {S : Set Y} {p : Q} {T : ℝ} {τ : Q → ℝ}
    (hT : 0 < T) (hτ : ContinuousAt τ p) (hbase : τ p = T)
    (hflight : ∀ t ∈ Ioo 0 T, ContinuousAt φ (p, t))
    (href : ∀ t ∈ Ioo 0 T, φ (p, t) ∉ closure S)
    (hstart : ∀ᶠ q in 𝓝 p, φ (q, 0) ∈ S)
    (hhit : ∀ᶠ q in 𝓝 p, φ (q, τ q) ∈ S)
    (hleave : ∀ᶠ z : Q × ℝ in 𝓝 (p, 0), φ z ∈ S → z.2 = 0)
    (harrive : ∀ᶠ z : Q × ℝ in 𝓝 (p, T), φ z ∈ S → τ z.1 = z.2) :
    ∀ᶠ q in 𝓝 p, IsFirstReturn (fun t => φ (q, t)) S (τ q) := by
  have hpos : ∀ᶠ q in 𝓝 p, 0 < τ q := hτ.eventually (lt_mem_nhds (hbase ▸ hT))
  let scale : Q × ℝ → Q × ℝ := fun z => (z.1, z.2 * τ z.1)
  have hscale (u : ℝ) : Tendsto scale (𝓝 (p, u)) (𝓝 (p, u * T)) := by
    have h : ContinuousAt scale (p, u) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (hτ.comp continuousAt_fst))
    simpa only [scale, hbase] using h.tendsto
  have hall : ∀ᶠ q in 𝓝 p, ∀ u ∈ Icc (0 : ℝ) 1,
      u ∈ Ioo (0 : ℝ) 1 → φ (q, u * τ q) ∉ S := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    rcases hu.1.eq_or_lt with hu0 | hu0
    · subst u
      have h := hscale 0
      rw [zero_mul] at h
      filter_upwards [h hleave, continuousAt_fst.tendsto hpos] with z hz hq
      intro hz01 hzS
      exact (mul_pos hz01.1 hq).ne' (hz hzS)
    rcases hu.2.lt_or_eq with hu1 | hu1
    · have huT : u * T ∈ Ioo 0 T := ⟨mul_pos hu0 hT, (mul_lt_of_lt_one_left hT hu1)⟩
      have hnot : ∀ᶠ z : Q × ℝ in 𝓝 (p, u * T), φ z ∈ (closure S)ᶜ :=
        (hflight _ huT).eventually (isClosed_closure.isOpen_compl.mem_nhds (href _ huT))
      filter_upwards [hscale u hnot] with z hz
      exact fun _ hmem => hz (subset_closure hmem)
    · subst u
      have h := hscale 1
      rw [one_mul] at h
      filter_upwards [h harrive, continuousAt_fst.tendsto hpos] with z hz hq
      intro hz01 hzS
      exact (mul_lt_of_lt_one_left hq hz01.2).ne' (hz hzS)
  filter_upwards [hall, hpos, hstart, hhit] with q hq hp hs hh
  refine ⟨hp, hs, hh, ?_⟩
  intro t ht
  have hu : t / τ q ∈ Ioo 0 1 := ⟨div_pos ht.1 hp, (div_lt_one hp).2 ht.2⟩
  simpa only [div_mul_cancel₀ _ hp.ne'] using hq _ ⟨hu.1.le, hu.2.le⟩ hu

/-- A genuine local first return for a C¹ parameterized flight. The scalar
section equation may have other branches away from the terminal point. For a
half-section, the local chart condition only needs to hold near that point.
The open neighborhood and positive return time are shared by all earlier-hit
exclusions. Both the time and the returned state are C¹ on that neighborhood. -/
theorem exists_contDiffOn_firstReturn
    (φ : P × ℝ → X) (S : Set X) (height : X → ℝ) (p : P) (T : ℝ)
    (hT : 0 < T) (hflight : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 φ (p, t))
    (hheight : ContDiff ℝ 1 height)
    (hsection : ∀ x ∈ S, height x = 0)
    (hchart : ∀ᶠ x in 𝓝 (φ (p, T)), height x = 0 → x ∈ S)
    (hstart : ∀ᶠ q in 𝓝 p, φ (q, 0) ∈ S) (hend : φ (p, T) ∈ S)
    (hdepart : deriv (fun t => height (φ (p, t))) 0 ≠ 0)
    (harrive : deriv (fun t => height (φ (p, t))) T ≠ 0)
    (href : ∀ t ∈ Ioo 0 T, φ (p, t) ∉ closure S) :
    ∃ (U : Set P) (τ : P → ℝ), IsOpen U ∧ p ∈ U ∧ τ p = T ∧
      ContDiffOn ℝ 1 τ U ∧ ContDiffOn ℝ 1 (fun q => φ (q, τ q)) U ∧
      ∀ q ∈ U, IsFirstReturn (fun t => φ (q, t)) S (τ q) := by
  let g : P × ℝ → ℝ := fun z => height (φ z)
  have h0 := hflight 0 ⟨le_rfl, hT.le⟩
  have h1 := hflight T ⟨hT.le, le_rfl⟩
  have hg0 : ContDiffAt ℝ 1 g (p, 0) := hheight.contDiffAt.comp _ h0
  have hg1 : ContDiffAt ℝ 1 g (p, T) := hheight.contDiffAt.comp _ h1
  obtain ⟨σ, _, _, _, hσgraph⟩ :=
    exists_contDiffAt_time_of_transverse hg0 (hsection _ hstart.self_of_nhds) hdepart
  obtain ⟨τ, hτbase, hτC, hτlevel, hτgraph⟩ :=
    exists_contDiffAt_time_of_transverse hg1 (hsection _ hend) harrive
  have hzero : ∀ᶠ q in 𝓝 p, σ q = 0 := by
    have hfix : Tendsto (fun q : P => (q, (0 : ℝ))) (𝓝 p) (𝓝 (p, 0)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hfix hσgraph, hstart] with q hq hs
    exact hq.mp (hsection _ hs)
  have hleave : ∀ᶠ z : P × ℝ in 𝓝 (p, 0), φ z ∈ S → z.2 = 0 := by
    filter_upwards [hσgraph, continuousAt_fst.tendsto hzero] with z hz hσ hS
    exact (hz.mp (hsection _ hS)).symm.trans hσ
  have hterminal : ∀ᶠ z : P × ℝ in 𝓝 (p, T), φ z ∈ S → τ z.1 = z.2 :=
    hτgraph.mono fun _ hz hS => hz.mp (hsection _ hS)
  have hret : ContDiffAt ℝ 1 (fun q => φ (q, τ q)) p := by
    apply ContDiffAt.comp _ _ (contDiffAt_id.prodMk hτC)
    simpa only [id_eq, hτbase] using h1
  have hnear : ∀ᶠ q in 𝓝 p, φ (q, τ q) ∈ S := by
    have hgate : ∀ᶠ q in 𝓝 p, height (φ (q, τ q)) = 0 → φ (q, τ q) ∈ S :=
      hret.continuousAt.eventually (by simpa only [hτbase] using hchart)
    filter_upwards [hgate, hτlevel] with q hgate' hlevel
    exact hgate' hlevel
  have hfirst := eventually_firstReturn_of_endpoint_uniqueness hT hτC.continuousAt hτbase
    (fun t ht => (hflight t ⟨ht.1.le, ht.2.le⟩).continuousAt)
    href hstart hnear hleave hterminal
  have hall := (hτC.eventually (by simp)).and ((hret.eventually (by simp)).and hfirst)
  obtain ⟨U, hU, hUopen, hpU⟩ := mem_nhds_iff.mp hall
  exact ⟨U, τ, hUopen, hpU, hτbase, fun q hq => (hU hq).1.contDiffWithinAt,
    fun q hq => (hU hq).2.1.contDiffWithinAt, fun q hq => (hU hq).2.2⟩


/-- The first return time as a single function, with default zero if a path
has no first positive return. On a transverse family the theorem below shows
that this function agrees with each local implicit branch. -/
noncomputable def firstReturnTime {Y : Type*} (path : ℝ → Y) (S : Set Y) : ℝ :=
  open Classical in
  if h : ∃ t, IsFirstReturn path S t then h.choose else 0

theorem IsFirstReturn.firstReturnTime_eq {Y : Type*} {path : ℝ → Y} {S : Set Y} {t : ℝ}
    (h : IsFirstReturn path S t) : firstReturnTime path S = t := by
  have hex : ∃ t, IsFirstReturn path S t := ⟨t, h⟩
  simpa only [firstReturnTime, dite_eq_left hex] using hex.choose_spec.isLeast.unique h.isLeast

/-- Geometric hypotheses on one member of a reference family. They involve
only a reference endpoint, its scalar transversal, the reference flight,
and the initial section condition for nearby input data. -/
structure TransverseReference (φ : P × ℝ → X) (S : Set X)
    (height : X → ℝ) (p : P) (T : ℝ) : Prop where
  positive : 0 < T
  flight : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 φ (p, t)
  chart : ∀ᶠ x in 𝓝 (φ (p, T)), height x = 0 → x ∈ S
  starts : ∀ᶠ q in 𝓝 p, φ (q, 0) ∈ S
  ends : φ (p, T) ∈ S
  transverse_start : deriv (fun t => height (φ (p, t))) 0 ≠ 0
  transverse_end : deriv (fun t => height (φ (p, t))) T ≠ 0
  avoids_closure : ∀ t ∈ Ioo 0 T, φ (p, t) ∉ closure S

variable {A B : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- The same perturbation neighborhood works on an entire compact family of
initial section labels. First-hit minimality glues all local time selectors.
No pre-existing continuity of the reference period function is required. -/
theorem exists_firstReturn_compact_family
    (φ : (A × B) × ℝ → X) (S : Set X) (height : X → ℝ) (a₀ : A)
    (K : Set B) (hK : IsCompact K) (T : B → ℝ)
    (hheight : ContDiff ℝ 1 height) (hsection : ∀ x ∈ S, height x = 0)
    (href : ∀ b ∈ K, TransverseReference φ S height (a₀, b) (T b)) :
    ∃ (τ : A × B → ℝ) (V : Set A) (W : Set (A × B)),
      IsOpen V ∧ a₀ ∈ V ∧ IsOpen W ∧ V ×ˢ K ⊆ W ∧
      (∀ b ∈ K, τ (a₀, b) = T b) ∧
      ContDiffOn ℝ 1 τ W ∧ ContDiffOn ℝ 1 (fun q => φ (q, τ q)) W ∧
      ∀ q ∈ W, IsFirstReturn (fun t => φ (q, t)) S (τ q) := by
  let τ : A × B → ℝ := fun q => firstReturnTime (fun t => φ (q, t)) S
  let good : Set (A × B) :=
    {q | ContDiffAt ℝ 1 τ q ∧ ContDiffAt ℝ 1 (fun d => φ (d, τ d)) q ∧
          IsFirstReturn (fun t => φ (q, t)) S (τ q)}
  let W := interior good
  have hbase : ∀ b ∈ K, (a₀, b) ∈ W ∧ τ (a₀, b) = T b := by
    intro b hb
    have h := href b hb
    obtain ⟨U, θ, hU, hbU, hbθ, hθ, hret, hfirst⟩ :=
      exists_contDiffOn_firstReturn φ S height (a₀, b) (T b) h.positive h.flight
        hheight hsection h.chart h.starts h.ends h.transverse_start h.transverse_end
        h.avoids_closure
    have heq : EqOn τ θ U := fun q hq => (hfirst q hq).firstReturnTime_eq
    have eqAt (q : A × B) (hq : q ∈ U) : τ =ᶠ[𝓝 q] θ :=
      Filter.mem_of_superset (hU.mem_nhds hq) heq
    have hUG : U ⊆ good := by
      intro q hq
      have heτ := eqAt q hq
      refine ⟨((hθ.contDiffAt (hU.mem_nhds hq)).congr_of_eventuallyEq heτ),
        (hret.contDiffAt (hU.mem_nhds hq)).congr_of_eventuallyEq ?_, ?_⟩
      · exact heτ.mono fun z hz => congrArg (fun v => φ (z, v)) hz
      · rw [heq hq]
        exact hfirst q hq
    exact ⟨interior_maximal hUG hU hbU, (heq hbU).trans hbθ⟩
  have hw : ∀ᶠ a in 𝓝 a₀, ∀ b ∈ K, (a, b) ∈ W := by
    apply hK.eventually_forall_of_forall_eventually
    intro b hb
    exact isOpen_interior.mem_nhds (hbase b hb).1
  obtain ⟨V, hV, hVopen, haV⟩ := mem_nhds_iff.mp hw
  exact ⟨τ, V, W, hVopen, haV, isOpen_interior,
    fun q hq => hV hq.1 q.2 hq.2, fun b hb => (hbase b hb).2,
    fun q hq => (interior_subset hq).1.contDiffWithinAt,
    fun q hq => (interior_subset hq).2.1.contDiffWithinAt,
    fun q hq => (interior_subset hq).2.2⟩

/-- A property valid in a neighborhood of every point of the reference time
strip holds throughout the compact flight cut off at a nearby varying time. -/
theorem eventually_forall_Icc_varying_time {Q : Type*} [TopologicalSpace Q]
    {p : Q} {T : ℝ} {τ : Q → ℝ} {R : Q → ℝ → Prop} (hT : 0 < T)
    (hc : ContinuousAt τ p) (hbase : τ p = T)
    (hR : ∀ t ∈ Icc 0 T, ∀ᶠ z : Q × ℝ in 𝓝 (p, t), R z.1 z.2) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc 0 (τ q), R q t := by
  have hpos : ∀ᶠ q in 𝓝 p, 0 < τ q := hc.eventually (lt_mem_nhds (hbase ▸ hT))
  have hall : ∀ᶠ q in 𝓝 p, ∀ u ∈ Icc (0 : ℝ) 1, R q (u * τ q) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have hscale : ContinuousAt (fun z : Q × ℝ => (z.1, z.2 * τ z.1)) (p, u) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (hc.comp continuousAt_fst))
    have hut : u * T ∈ Icc 0 T :=
      ⟨mul_nonneg hu.1 hT.le, mul_le_of_le_one_left hT.le hu.2⟩
    exact hscale.eventually (by simpa only [hbase] using hR _ hut)
  filter_upwards [hall, hpos] with q hq hp
  intro t ht
  have hu : t / τ q ∈ Icc 0 1 := ⟨div_nonneg ht.1 hp.le, (div_le_one hp).2 ht.2⟩
  simpa only [div_mul_cancel₀ _ hp.ne'] using hq _ hu

/-- The ODE on a solution tube survives cutting the flight at its first
return. The ODE assumption is local near each reference time and includes
a time neighborhood past the reference return. -/
theorem eventually_isIntegralCurveOn_returnInterval {Q : Type*} [TopologicalSpace Q]
    {φ : Q × ℝ → X} {v : Q → ℝ → X → X} {p : Q} {T : ℝ} {τ : Q → ℝ}
    (hT : 0 < T) (hc : ContinuousAt τ p) (hbase : τ p = T)
    (hode : ∀ t ∈ Icc 0 T, ∀ᶠ z : Q × ℝ in 𝓝 (p, t),
      HasDerivAt (fun s => φ (z.1, s)) (v z.1 z.2 (φ z)) z.2) :
    ∀ᶠ q in 𝓝 p, IsIntegralCurveOn (fun t => φ (q, t)) (v q) (Icc 0 (τ q)) := by
  have he := eventually_forall_Icc_varying_time (R := fun q t =>
    HasDerivAt (fun s => φ (q, s)) (v q t (φ (q, t))) t) hT hc hbase hode
  exact he.mono fun q h t ht => (h t ht).hasDerivWithinAt


/-- Continuity of a flight on a compact reference turn and continuity of its
positive terminal time imply Hausdorff convergence of its entire one-turn
images. The two inclusions compare states at the same fraction of each turn. -/
theorem tendsto_hausdorffDist_flightImages {Q Y : Type*}
    [TopologicalSpace Q] [PseudoMetricSpace Y] (φ : Q × ℝ → Y) (τ : Q → ℝ) (p : Q)
    (hT : 0 < τ p) (hc : ContinuousAt τ p)
    (hφ : ∀ t ∈ Icc 0 (τ p), ContinuousAt φ (p, t)) :
    Tendsto (fun q => Metric.hausdorffDist
      ((fun t => φ (q, t)) '' Icc 0 (τ q))
      ((fun t => φ (p, t)) '' Icc 0 (τ p))) (𝓝 p) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε / 2
  have hd : 0 < d := half_pos hε
  have hu : ∀ᶠ q in 𝓝 p, ∀ u ∈ Icc (0 : ℝ) 1,
      dist (φ (q, u * τ q)) (φ (p, u * τ p)) < d := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have htime : u * τ p ∈ Icc 0 (τ p) :=
      ⟨mul_nonneg hu.1 hT.le, mul_le_of_le_one_left hT.le hu.2⟩
    have hscale : ContinuousAt (fun z : Q × ℝ => (z.1, z.2 * τ z.1)) (p, u) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (hc.comp continuousAt_fst))
    have hmove : ContinuousAt (fun z : Q × ℝ => φ (z.1, z.2 * τ z.1)) (p, u) :=
      ContinuousAt.comp (g := φ) (f := fun z : Q × ℝ => (z.1, z.2 * τ z.1)) (x := (p, u))
        (hφ _ htime) hscale
    have href : ContinuousAt (fun z : Q × ℝ => φ (p, z.2 * τ p)) (p, u) :=
      ContinuousAt.comp (g := φ) (f := fun z : Q × ℝ => (p, z.2 * τ p)) (x := (p, u))
        (hφ _ htime) (continuousAt_const.prodMk (continuousAt_snd.mul continuousAt_const))
    exact (hmove.dist href).eventually_lt continuousAt_const (by simpa using hd)
  filter_upwards [hu, hc.eventually (lt_mem_nhds hT)] with q hf hq
  have convertTime {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : t ∈ Icc 0 s) :
      t / s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hs.le, (div_le_one hs).2 ht.2⟩
  have rescale {u s : ℝ} (hu' : u ∈ Icc 0 1) (hs : 0 < s) :
      u * s ∈ Icc 0 s := ⟨mul_nonneg hu'.1 hs.le, mul_le_of_le_one_left hs.le hu'.2⟩
  have hdist : Metric.hausdorffDist ((fun t => φ (q, t)) '' Icc 0 (τ q))
      ((fun t => φ (p, t)) '' Icc 0 (τ p)) ≤ d := by
    apply Metric.hausdorffDist_le_of_mem_dist hd.le
    · rintro x ⟨t, ht, rfl⟩
      have h := convertTime hq ht
      refine ⟨φ (p, (t / τ q) * τ p), ⟨_, rescale h hT, rfl⟩, ?_⟩
      simpa only [div_mul_cancel₀ _ hq.ne'] using (hf _ h).le
    · rintro y ⟨t, ht, rfl⟩
      have h := convertTime hT ht
      refine ⟨φ (q, (t / τ p) * τ q), ⟨_, rescale h hq, rfl⟩, ?_⟩
      rw [dist_comm]
      simpa only [div_mul_cancel₀ _ hT.ne'] using (hf _ h).le
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
    using hdist.trans_lt (half_lt_self hε)

omit [CompleteSpace P] in
private theorem eventually_deriv_snd_ne_zero {g : P × ℝ → ℝ} {p : P} {s : ℝ}
    (hg : ContDiffAt ℝ 1 g (p, s)) (hder : deriv (fun t => g (p, t)) s ≠ 0) :
    ∀ᶠ z : P × ℝ in 𝓝 (p, s), deriv (fun t => g (z.1, t)) z.2 ≠ 0 := by
  let d : P × ℝ → ℝ := fun z => fderiv ℝ g z (0, 1)
  have heq {z : P × ℝ} (hz : ContDiffAt ℝ 1 g z) :
      d z = deriv (fun t => g (z.1, t)) z.2 := by
    rcases z with ⟨q, u⟩
    exact (((hz.differentiableAt (by simp)).hasFDerivAt.comp u
      (hasFDerivAt_prodMk_right q u)).hasDerivAt.deriv).symm
  have hd : ContinuousAt d (p, s) := (hg.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hd₀ : d (p, s) ≠ 0 := (heq hg) ▸ hder
  filter_upwards [hg.eventually (by simp), hd.eventually_ne hd₀] with z hz hn
  exact (heq hz) ▸ hn

/-- A finite collection of distinct simple zeros of a normalized displacement
admits simultaneously defined, distinct C¹ branches. Their values are pinned
to the selected reference energies, so the labels also give convergence of
the cycles when composed with a continuous compact flight. -/
theorem exists_contDiffOn_simpleZero_branches {I : Type*} [Finite I] (g : P × ℝ → ℝ)
    (p : P) (s : I → ℝ) (hs : Function.Injective s)
    (hg : ∀ i, ContDiffAt ℝ 1 g (p, s i)) (hzero : ∀ i, g (p, s i) = 0)
    (hder : ∀ i, deriv (fun t => g (p, t)) (s i) ≠ 0) :
    ∃ (U : Set P) (z : I → P → ℝ), IsOpen U ∧ p ∈ U ∧
      (∀ i, z i p = s i ∧ ContDiffOn ℝ 1 (z i) U) ∧
      (∀ q ∈ U, Function.Injective (fun i => z i q)) ∧
      ∀ q ∈ U, ∀ i, g (q, z i q) = 0 ∧ deriv (fun t => g (q, t)) (z i q) ≠ 0 := by
  classical
  choose z hbase hC hZ _ using fun i =>
    exists_contDiffAt_time_of_transverse (hg i) (hzero i) (hder i)
  have hgood (i : I) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 (z i) q ∧
      g (q, z i q) = 0 ∧ deriv (fun t => g (q, t)) (z i q) ≠ 0 := by
    have hgraph : Tendsto (fun q => (q, z i q)) (𝓝 p) (𝓝 (p, s i)) := by
      simpa only [id_eq, hbase] using (continuousAt_id.prodMk (hC i).continuousAt).tendsto
    exact ((hC i).eventually (by simp)).and
      ((hZ i).and (hgraph (eventually_deriv_snd_ne_zero (hg i) (hder i))))
  have hsep (i j : I) : ∀ᶠ q in 𝓝 p, i ≠ j → z i q ≠ z j q := by
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    have base : z i p ≠ z j p := by simpa only [hbase] using hs.ne hij
    exact (((hC i).continuousAt.ne_iff_eventually_ne (hC j).continuousAt).mp base).mono
      (fun _ h _ => h)
  have hall := (eventually_all.2 hgood).and (eventually_all.2 fun i => eventually_all.2 (hsep i))
  obtain ⟨U, hU, hUopen, hp⟩ := mem_nhds_iff.mp hall
  refine ⟨U, z, hUopen, hp, fun i => ⟨hbase i, fun q hq => ((hU hq).1 i).1.contDiffWithinAt⟩,
    ?_, fun q hq i => ((hU hq).1 i).2⟩
  intro q hq i j hij
  by_contra hne
  exact (hU hq).2 i j hne hij

end PlanarDynamics
