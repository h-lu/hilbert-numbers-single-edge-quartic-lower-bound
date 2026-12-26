module

public import PlanarDynamics.SphereComponents
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! A positive continuous radial graph in the complex plane is a Jordan curve
with a unique bounded complementary component. The phase at the origin has an
arbitrary total value; every radial rescaling still fixes the origin. -/

@[expose] public noncomputable section

namespace PlanarDynamics

open Filter Metric Set Bornology
open scoped Topology

/-- Unit direction, with value one at the origin. -/
def direction (z : ℂ) : Circle := if hz : z = 0 then 1 else
  ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
    simp [hz])⟩

theorem coe_direction {z : ℂ} (hz : z ≠ 0) :
    (direction z : ℂ) = ‖z‖⁻¹ • z := by simp [direction, hz]

theorem continuousAt_direction {z : ℂ} (hz : z ≠ 0) : ContinuousAt direction z := by
  apply tendsto_subtype_rng.mpr
  rw [coe_direction hz]
  have heq : (fun w : ℂ => (direction w : ℂ)) =ᶠ[𝓝 z] fun w => ‖w‖⁻¹ • w :=
    (show ∀ᶠ w : ℂ in 𝓝 z, w ≠ 0 from isOpen_ne.mem_nhds hz).mono fun _ hw => coe_direction hw
  exact ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz)).smul
    continuousAt_id).tendsto.congr' heq.symm

@[simp] theorem direction_circle (u : Circle) : direction (u : ℂ) = u := by
  apply Circle.ext
  simp [coe_direction (Circle.coe_ne_zero u)]

theorem direction_pos_smul (a : ℝ) (ha : 0 < a) (z : ℂ) : direction (a • z) = direction z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · apply Circle.ext
    rw [coe_direction (smul_ne_zero ha.ne' hz), coe_direction hz, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha, smul_smul]
    have he : (a * ‖z‖)⁻¹ * a = ‖z‖⁻¹ := by field_simp
    rw [he]

theorem norm_smul_direction (z : ℂ) : ‖z‖ • (direction z : ℂ) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [coe_direction hz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

/-- Rescale along each ray by one value of the continuous function. -/
def radialMap (R : C(Circle, ℝ)) (z : ℂ) : ℂ := R (direction z) • z

theorem continuous_radialMap (R : C(Circle, ℝ)) : Continuous (radialMap R) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn R.continuous.continuousOn
    change Tendsto _ (𝓝 0) (𝓝 (R (direction 0) • (0 : ℂ)))
    rw [smul_zero]
    apply squeeze_zero_norm (a := fun w : ℂ => C * ‖w‖)
    · intro w
      rw [radialMap, norm_smul]
      exact mul_le_mul_of_nonneg_right (hC (direction w) (mem_univ _)) (norm_nonneg w)
    · simpa using (tendsto_norm_zero (E := ℂ)).const_mul C
  · exact (R.continuous.continuousAt.comp (continuousAt_direction hz)).smul continuousAt_id

/-- The global straightening map and its inverse. It sends the unit circle to
the positive radial graph and the unit disk to its bounded interior. -/
def radialHomeomorph (R : C(Circle, ℝ)) (hR : ∀ u, 0 < R u) : ℂ ≃ₜ ℂ := by
  let I : C(Circle, ℝ) := ⟨fun u => (R u)⁻¹, R.continuous.inv₀ fun u => (hR u).ne'⟩
  refine {
    toFun := radialMap R
    invFun := radialMap I
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := continuous_radialMap R
    continuous_invFun := continuous_radialMap I }
  · intro z
    change (R (direction (R (direction z) • z)))⁻¹ • (R (direction z) • z) = z
    rw [direction_pos_smul _ (hR _) z, smul_smul, inv_mul_cancel₀ (hR _).ne', one_smul]
  · intro z
    change R (direction ((R (direction z))⁻¹ • z)) • ((R (direction z))⁻¹ • z) = z
    rw [direction_pos_smul _ (inv_pos.mpr (hR _)) z, smul_smul, mul_inv_cancel₀ (hR _).ne', one_smul]

def radialGraph (R : C(Circle, ℝ)) : Set ℂ := range (fun u : Circle => R u • (u : ℂ))

def radialInterior (R : C(Circle, ℝ)) : Set ℂ := {z | ‖z‖ < R (direction z)}

theorem mem_radialGraph_iff {R : C(Circle, ℝ)} (hR : ∀ u, 0 < R u) {z : ℂ} :
    z ∈ radialGraph R ↔ ‖z‖ = R (direction z) := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [direction_pos_smul _ (hR _) _, direction_circle, norm_smul, Circle.norm_coe,
      Real.norm_eq_abs, abs_of_pos (hR _), mul_one]
  · intro h
    exact ⟨direction z, by change R (direction z) • (direction z : ℂ) = z; rw [← h, norm_smul_direction]⟩

theorem radialGraph_eq_preimage_sphere (R : C(Circle, ℝ)) (hR : ∀ u, 0 < R u) :
    radialGraph R = (radialHomeomorph R hR).symm ⁻¹' sphere 0 1 := by
  ext z
  rw [mem_radialGraph_iff hR]
  change _ ↔ dist ((R (direction z))⁻¹ • z) 0 = 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hR _))]
  rw [← div_eq_inv_mul, div_eq_one_iff_eq (hR _).ne']

theorem radialInterior_eq_preimage_ball (R : C(Circle, ℝ)) (hR : ∀ u, 0 < R u) :
    radialInterior R = (radialHomeomorph R hR).symm ⁻¹' ball 0 1 := by
  ext z
  change ‖z‖ < R (direction z) ↔ dist ((R (direction z))⁻¹ • z) 0 < 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hR _)),
    ← div_eq_inv_mul, div_lt_one (hR _)]

theorem radialInterior_eq_component {R : C(Circle, ℝ)} (hR : ∀ u, 0 < R u) {z : ℂ}
    (hz : z ∈ radialInterior R) :
    radialInterior R = connectedComponentIn (radialGraph R)ᶜ z := by
  rw [radialInterior_eq_preimage_ball R hR] at hz ⊢
  rw [radialGraph_eq_preimage_sphere R hR]
  exact (component_preimage_sphere_compl_of_norm_lt (radialHomeomorph R hR).symm
    (by simpa [mem_ball] using hz)).symm

theorem radial_bounded_component_iff {R : C(Circle, ℝ)} (hR : ∀ u, 0 < R u) {z : ℂ}
    (hz : z ∉ radialGraph R) :
    IsBounded (connectedComponentIn (radialGraph R)ᶜ z) ↔ z ∈ radialInterior R := by
  rw [radialGraph_eq_preimage_sphere R hR] at hz ⊢
  rw [radialInterior_eq_preimage_ball R hR]
  exact bounded_component_preimage_sphere_compl_iff _ zero_le_one hz

theorem zero_mem_radialInterior {R : C(Circle, ℝ)} (hR : ∀ u, 0 < R u) :
    (0 : ℂ) ∈ radialInterior R := by
  simpa [radialInterior] using hR (direction 0)

theorem radialInterior_strict_of_lt {R S : C(Circle, ℝ)} (hR : ∀ u, 0 < R u)
    (hRS : ∀ u, R u < S u) : radialInterior R ⊂ radialInterior S := by
  refine ssubset_iff_exists.mpr ⟨fun z hz => lt_trans hz (hRS _), ?_⟩
  let z := R 1 • ((1 : Circle) : ℂ)
  have hd : direction z = 1 := (direction_pos_smul _ (hR _) _).trans (direction_circle 1)
  have hn : ‖z‖ = R 1 := by simp [z, abs_of_pos (hR _)]
  exact ⟨z, by change ‖z‖ < S (direction z); rw [hn, hd]; exact hRS _,
    by change ¬ ‖z‖ < R (direction z); simp [hd, hn]⟩

private theorem ordered_radii_of_one {R S : C(Circle, ℝ)}
    (ha : ∀ u, R u ≠ S u) (hb : R 1 < S 1) : ∀ u, R u < S u := by
  intro u
  have hc : Continuous (fun q : Circle => S q - R q) := S.continuous.sub R.continuous
  have h := isPreconnected_univ.lt_of_ne hc.continuousOn
    (fun x _ => sub_ne_zero.mpr (ha x).symm)
    ⟨1, mem_univ _, sub_pos.mpr hb⟩ (mem_univ u)
  exact sub_pos.mp h

/-- Two disjoint positive radial graphs have their radii in one strict order
on the entire circle and their bounded interiors form one strict nest. -/
theorem strict_nest_of_disjoint_radialGraphs {R S : C(Circle, ℝ)}
    (hR : ∀ u, 0 < R u) (hS : ∀ u, 0 < S u) (hd : Disjoint (radialGraph R) (radialGraph S)) :
    radialInterior R ⊂ radialInterior S ∨ radialInterior S ⊂ radialInterior R := by
  have ha (u : Circle) : R u ≠ S u := by
    intro heq
    apply Set.disjoint_left.mp hd (show R u • (u : ℂ) ∈ radialGraph R from ⟨u, rfl⟩)
    exact ⟨u, by simp [heq]⟩
  rcases lt_or_gt_of_ne (ha 1) with h | h
  · exact Or.inl (radialInterior_strict_of_lt hR (ordered_radii_of_one ha h))
  · exact Or.inr (radialInterior_strict_of_lt hS (ordered_radii_of_one (fun u => (ha u).symm) h))

/-- Every compact subset away from the origin that meets each positive ray in
exactly one point is the graph of a positive continuous radius. -/
theorem exists_radialGraph_of_direction_bijective {K : Set ℂ} (hK : IsCompact K) (hz : 0 ∉ K)
    (hf : Function.Bijective (fun p : K => direction p)) :
    ∃ R : C(Circle, ℝ), (∀ u, 0 < R u) ∧ K = radialGraph R := by
  let f : K → Circle := fun p => direction p
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun p =>
    (continuousAt_direction (fun he => hz (he ▸ p.2))).comp continuousAt_subtype_val
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : K ≃ₜ Circle := (Equiv.ofBijective f hf).toHomeomorphOfContinuousClosed hcont hcont.isClosedMap
  let R : C(Circle, ℝ) := ⟨fun q => ‖(e.symm q : ℂ)‖,
    continuous_norm.comp (continuous_subtype_val.comp e.symm.continuous)⟩
  have hp (q : Circle) : 0 < R q :=
    norm_pos_iff.mpr (fun he => hz (he ▸ (e.symm q).2))
  refine ⟨R, hp, ?_⟩
  ext z
  constructor
  · intro h
    let p : K := ⟨z, h⟩
    rw [mem_radialGraph_iff hp]
    change ‖(p : ℂ)‖ = ‖(e.symm (e p) : ℂ)‖
    rw [e.symm_apply_apply]
  · rintro ⟨q, rfl⟩
    let p := e.symm q
    have he : direction (p : ℂ) = q := e.apply_symm_apply _
    have heq : R q • (q : ℂ) = p := by
      change ‖(p : ℂ)‖ • (q : ℂ) = p
      rw [← he, norm_smul_direction]
    change R q • (q : ℂ) ∈ K
    rw [heq]
    exact p.2

/-- A closed, nonvanishing flight with strictly increasing continuous lifted
angle of total increment 2π gives a positive continuous radial graph. -/
theorem radialGraph_of_one_turn {a b : ℝ} (hab : a < b) {γ : ℝ → ℂ} {θ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hn : ∀ t ∈ Icc a b, γ t ≠ 0) (hloop : γ b = γ a)
    (hc : ContinuousOn θ (Icc a b)) (hm : StrictMonoOn θ (Icc a b))
    (hphase : ∀ t ∈ Icc a b, direction (γ t) = Circle.exp (θ t))
    (hfull : θ b = θ a + 2 * Real.pi) :
    ∃ R : C(Circle, ℝ), (∀ u, 0 < R u) ∧ γ '' Icc a b = radialGraph R := by
  apply exists_radialGraph_of_direction_bijective (isCompact_Icc.image_of_continuousOn hγ)
    (by rintro ⟨t, ht, eq⟩; exact hn t ht eq)
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have repr (z : γ '' Icc a b) : ∃ t ∈ Ico a b, γ t = z := by
    obtain ⟨t, ht, eq⟩ := z.2
    rcases ht.2.lt_or_eq with lt | rfl
    · exact ⟨t, ⟨ht.1, lt⟩, eq⟩
    · exact ⟨a, ⟨le_rfl, hab⟩, hloop.symm.trans eq⟩
  have hmap {t : ℝ} (ht : t ∈ Ico a b) : θ t ∈ Ico (θ a) (θ b) :=
    ⟨hm.monotoneOn ha (Ico_subset_Icc_self ht) ht.1, hm (Ico_subset_Icc_self ht) hb ht.2⟩
  constructor
  · intro z w he
    obtain ⟨t, ht, eqt⟩ := repr z
    obtain ⟨s, hs, eqs⟩ := repr w
    change direction (z : ℂ) = direction (w : ℂ) at he
    rw [← eqt, ← eqs, hphase t (Ico_subset_Icc_self ht), hphase s (Ico_subset_Icc_self hs)] at he
    have eqθ := Circle.exp_injOn_Ico (by linarith : θ b - θ a ≤ 2 * Real.pi) (hmap ht) (hmap hs) he
    have eqts := hm.injOn (Ico_subset_Icc_self ht) (Ico_subset_Icc_self hs) eqθ
    exact Subtype.ext (eqt.symm.trans ((congrArg γ eqts).trans eqs))
  · intro u
    have hs : Circle.exp '' Icc (θ a) (θ b) = univ := by
      rw [hfull, Circle.periodic_exp.image_Icc Real.two_pi_pos, Circle.exp_surjective.range_eq]
    obtain ⟨v, hv, hvu⟩ := (show u ∈ Circle.exp '' Icc (θ a) (θ b) by rw [hs]; trivial)
    obtain ⟨t, ht, eq⟩ := intermediate_value_Icc hab.le hc hv
    exact ⟨⟨γ t, mem_image_of_mem _ ht⟩, (hphase t ht).trans ((congrArg Circle.exp eq).trans hvu)⟩

/-- Transport the bounded component of a radial graph to any proper metric
plane carrying a global homeomorphism to ℂ, for example a polynomial shear. -/
theorem charted_radial_bounded_component_iff {X : Type*} [MetricSpace X] [ProperSpace X]
    (e : X ≃ₜ ℂ) {R : C(Circle, ℝ)} (hR : ∀ u, 0 < R u) {p : X}
    (hp : p ∉ e ⁻¹' radialGraph R) :
    IsBounded (connectedComponentIn (e ⁻¹' radialGraph R)ᶜ p) ↔ e p ∈ radialInterior R := by
  rw [radialGraph_eq_preimage_sphere R hR] at hp ⊢
  rw [radialInterior_eq_preimage_ball R hR]
  exact bounded_component_preimage_sphere_compl_iff (e.trans (radialHomeomorph R hR).symm)
    zero_le_one hp

theorem charted_radialInterior_eq_component {X : Type*} [MetricSpace X] (e : X ≃ₜ ℂ)
    {R : C(Circle, ℝ)} (hR : ∀ u, 0 < R u) {p : X} (hp : e p ∈ radialInterior R) :
    e ⁻¹' radialInterior R = connectedComponentIn (e ⁻¹' radialGraph R)ᶜ p := by
  rw [radialGraph_eq_preimage_sphere R hR, radialInterior_eq_preimage_ball R hR]
  rw [radialInterior_eq_preimage_ball R hR] at hp
  exact (component_preimage_sphere_compl_of_norm_lt
    (e.trans (radialHomeomorph R hR).symm) (by simpa [mem_ball] using hp)).symm

theorem direction_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    direction (z * w) = direction z * direction w := by
  apply Circle.ext
  rw [coe_direction (mul_ne_zero hz hw), Circle.coe_mul, coe_direction hz, coe_direction hw,
    norm_mul, mul_inv_rev, Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul]
  ring

theorem direction_cexp (z : ℂ) : direction (Complex.exp z) = Circle.exp z.im := by
  have he : Complex.exp z = Real.exp z.re • (Circle.exp z.im : ℂ) := by
    rw [Complex.real_smul, Complex.ofReal_exp, Circle.coe_exp, ← Complex.exp_add, Complex.re_add_im]
  rw [he, direction_pos_smul _ (Real.exp_pos _) _, direction_circle]

theorem angle_increment_of_first_ray_return {a b : ℝ} (hab : a < b)
    {θ : ℝ → ℝ} (hc : ContinuousOn θ (Icc a b)) (hm : StrictMonoOn θ (Icc a b))
    (hhit : Circle.exp (θ b) = Circle.exp (θ a))
    (hfirst : ∀ t ∈ Ioo a b, Circle.exp (θ t) ≠ Circle.exp (θ a)) :
    θ b = θ a + 2 * Real.pi := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have inc := hm ha hb hab
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hhit
  have hkpos : (0 : ℝ) < k := by
    have hm' : 0 < (k : ℝ) * (2 * Real.pi) := by linarith
    exact pos_of_mul_pos_left hm' Real.two_pi_pos.le
  have hone : (1 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℤ) < k by exact_mod_cast hkpos)
  have hkge : (1 : ℝ) ≤ k := by exact_mod_cast hone
  have lower : θ a + 2 * Real.pi ≤ θ b := by
    have := mul_le_mul_of_nonneg_right hkge Real.two_pi_pos.le
    linarith
  apply le_antisymm _ lower
  by_contra! hupper
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab.le hc
    (show θ a + 2 * Real.pi ∈ Icc (θ a) (θ b) from ⟨by linarith [Real.two_pi_pos], hupper.le⟩)
  have ht' : t ∈ Ioo a b := by
    refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
    · rintro rfl; linarith [Real.two_pi_pos]
    · rintro rfl; linarith
  exact hfirst t ht' (by rw [he, Circle.exp_add_two_pi])

/-- A parametrization as a homeomorphism onto the whole radial graph. -/
def radialGraphHomeomorph (R : C(Circle, ℝ)) (hR : ∀ u, 0 < R u) : Circle ≃ₜ radialGraph R := by
  let f : Circle → radialGraph R := fun u => ⟨R u • (u : ℂ), u, rfl⟩
  have hc : Continuous f := (R.continuous.smul continuous_subtype_val).subtype_mk _
  have hd (u : Circle) : direction (f u) = u :=
    (direction_pos_smul _ (hR _) _).trans (direction_circle u)
  have hbij : Function.Bijective f := by
    constructor
    · intro u v he
      calc
        u = direction (f u) := (hd _).symm
        _ = direction (f v) := congrArg (fun z : radialGraph R => direction z) he
        _ = v := hd _
    · rintro ⟨z, u, rfl⟩
      exact ⟨u, rfl⟩
  exact (Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed hc hc.isClosedMap

theorem frontier_radialInterior (R : C(Circle, ℝ)) (hR : ∀ u, 0 < R u) :
    frontier (radialInterior R) = radialGraph R := by
  rw [radialInterior_eq_preimage_ball R hR, radialGraph_eq_preimage_sphere R hR,
    ← Homeomorph.preimage_frontier, frontier_ball _ one_ne_zero]

theorem charted_strict_nest_of_disjoint_radialGraphs {X : Type*} [TopologicalSpace X] (e : X ≃ₜ ℂ)
    {R S : C(Circle, ℝ)} (hR : ∀ u, 0 < R u) (hS : ∀ u, 0 < S u)
    (hd : Disjoint (radialGraph R) (radialGraph S)) :
    e ⁻¹' radialInterior R ⊂ e ⁻¹' radialInterior S ∨
    e ⁻¹' radialInterior S ⊂ e ⁻¹' radialInterior R := by
  have lift {U V : Set ℂ} (h : U ⊂ V) : e ⁻¹' U ⊂ e ⁻¹' V := by
    obtain ⟨z, hzV, hzU⟩ := Set.exists_of_ssubset h
    exact ssubset_iff_exists.mpr ⟨preimage_mono h.le, e.symm z,
      by simpa only [mem_preimage, e.apply_symm_apply] using hzV,
      by simpa only [mem_preimage, e.apply_symm_apply] using hzU⟩
  exact (strict_nest_of_disjoint_radialGraphs hR hS hd).imp lift lift

end PlanarDynamics
