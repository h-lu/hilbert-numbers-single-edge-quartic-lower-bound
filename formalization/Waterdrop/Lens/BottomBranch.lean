module

public import Waterdrop.Analysis.ImplicitGraph
public import Waterdrop.Lens.ChordGap
public import Mathlib.Analysis.Convex.Mul

/-! The positive branch of (D.1), its compact-uniform spatial jets and the
secant comparison needed for the positive speed on the lens. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens
open Set Filter Polynomial ChordExtension
open scoped Topology ContDiff Polynomial

def realSecant (α : ℚ) (k : ℕ) (z : ℝ) : ℝ :=
  (1-(α:ℝ))^k+(slope α k:ℝ)*(z-(1-α))

theorem realSecant_ends {α : ℚ} (ha : α ≠ 0) (k : ℕ) :
    realSecant α k (1-α) = (1-(α:ℝ))^k ∧ realSecant α k (1+α) = (1+(α:ℝ))^k := by
  obtain ⟨hl,hr⟩ := secant_ends ha k
  exact ⟨by simp [realSecant],by simpa [realSecant,secant] using congrArg (fun q : ℚ => (q:ℝ)) hr⟩

theorem pow_le_realSecant {α : ℚ} (ha : 0 < α) (ha' : α < 1) (k : ℕ)
    {z : ℝ} (hz : z ∈ Icc (1-α:ℝ) (1+α)) : z^k ≤ realSecant α k z := by
  have haR : 0 < (α:ℝ) := by exact_mod_cast ha
  have hsmall : (α:ℝ) < 1 := by exact_mod_cast ha'
  obtain ⟨a,b,ha₀,hb₀,hab,eqn⟩ := Icc_subset_segment (𝕜 := ℝ) hz
  have convex := (convexOn_pow (𝕜 := ℝ) k).2 (show (1-α:ℝ) ∈ Ici 0 from (sub_pos.mpr hsmall).le)
    (show (1+α:ℝ) ∈ Ici 0 by change 0 ≤ 1+(α:ℝ); linarith) ha₀ hb₀ hab
  simp only [smul_eq_mul] at eqn convex
  have mix : realSecant α k (a*(1-α)+b*(1+α)) =
      a*realSecant α k (1-α)+b*realSecant α k (1+α) := by
    unfold realSecant
    linear_combination ((slope α k:ℝ)*(1-α)-(1-α:ℝ)^k)*hab
  rw [← eqn,mix,(realSecant_ends ha.ne' k).1,(realSecant_ends ha.ne' k).2]
  exact convex

/-- The ordinate φ as a function of the real deformation and z. -/
def ordinate (m d : ℕ) (α : ℚ) (θ z : ℝ) : ℝ :=
  ImplicitGraph.branch (fun u => u^d) (fun x => x^m) (realSecant α (m*d)) (θ,z)

theorem ordinate_germ (m d : ℕ) (α : ℚ) (z : ℝ) :
    ContDiffAt ℝ ω (Function.uncurry (ordinate m d α)) (0,z) ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (0,z), ordinate m d α q.1 q.2+q.1*(ordinate m d α q.1 q.2)^d =
        q.2^m+q.1*realSecant α (m*d) q.2 := by
  exact ImplicitGraph.germ _ _ _ (contDiff_id.pow d) (contDiff_id.pow m)
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))) z

theorem ordinate_zero (m d : ℕ) (α : ℚ) : ordinate m d α 0 = fun z => z^m := by
  funext z
  simpa using (ordinate_germ m d α z).2.self_of_nhds

theorem ordinate_uniform_jets (m d : ℕ) (α : ℚ) {K : Set ℝ} (hK : IsCompact K) (k : ℕ) :
    TendstoUniformlyOn (fun θ => iteratedDeriv k (ordinate m d α θ))
      (iteratedDeriv k (fun z : ℝ => z^m)) (𝓝 0) K := by
  simpa only [Function.uncurry_apply_pair,ordinate_zero] using
    CompactBranch.uniform_iterated_slice (F := Function.uncurry (ordinate m d α)) hK
      (fun z _ => (ordinate_germ m d α z).1) k

theorem power_left_strictMonoOn (d : ℕ) {θ : ℝ} (hp : 0 ≤ θ) :
    StrictMonoOn (fun u : ℝ => u+θ*u^d) (Ici 0) :=
  fun _ hx _ _ lt => add_lt_add_of_lt_of_le lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx lt.le _) hp)

/-- For a single range of θ, the branch is regular and positive at every
point, uniquely solves (D.1) among nonnegative ordinates, and stays above
z^m by at most θ times the power-secant gap. -/
theorem ordinate_regular {α : ℚ} (ha : 0 < α) (ha' : α < 1) (m d : ℕ) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ z ∈ Icc (1-α:ℝ) (1+α),
      let v := ordinate m d α θ z
      ContDiffAt ℝ ω (Function.uncurry (ordinate m d α)) (θ,z) ∧ 0 < v ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 (θ,z), ordinate m d α q.1 q.2+q.1*(ordinate m d α q.1 q.2)^d =
        q.2^m+q.1*realSecant α (m*d) q.2) ∧
      (∀ y : ℝ, 0 ≤ y → (y+θ*y^d = z^m+θ*realSecant α (m*d) z ↔ y=v)) ∧
      z^m ≤ v ∧ v-z^m ≤ θ*(realSecant α (m*d) z-z^(m*d)) := by
  have small : (α:ℝ) < 1 := by exact_mod_cast ha'
  have all : ∀ᶠ θ : ℝ in 𝓝 0, ∀ z ∈ Icc (1-α:ℝ) (1+α),
      ContDiffAt ℝ ω (Function.uncurry (ordinate m d α)) (θ,z) ∧ 0 < ordinate m d α θ z ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (θ,z), ordinate m d α q.1 q.2+q.1*(ordinate m d α q.1 q.2)^d =
        q.2^m+q.1*realSecant α (m*d) q.2 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro z hz
    obtain ⟨sm,eqn⟩ := ordinate_germ m d α z
    have positive : 0 < ordinate m d α 0 z := by rw [ordinate_zero]; exact pow_pos (lt_of_lt_of_le (by linarith) hz.1) _
    exact (sm.eventually (by simp)).and ((sm.continuousAt.eventually (lt_mem_nhds positive)).and
      (eventually_eventually_nhds.mpr eqn))
  filter_upwards [all.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ)] with θ h hp
  intro z hz
  obtain ⟨sm,vp,hv⟩ := h z hz
  have eqn := hv.self_of_nhds
  let v := ordinate m d α θ z
  have mono := power_left_strictMonoOn d hp.le
  have zp : 0 < z := (sub_pos.mpr small).trans_le hz.1
  have below : z^m ≤ v := by
    apply (mono.le_iff_le (pow_nonneg zp.le m) vp.le).mp
    change z^m+θ*(z^m)^d ≤ v+θ*v^d
    rw [eqn,← pow_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_realSecant ha ha' _ hz) hp.le)
  refine ⟨sm,vp,hv,fun y hy => ⟨fun e => mono.injOn hy vp.le (e.trans eqn.symm),
    fun e => e ▸ eqn⟩,below,?_⟩
  have cap := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg zp.le m) below d) hp.le
  rw [← pow_mul] at cap
  change v+θ*v^d = _ at eqn
  linarith only [eqn,cap]

end Waterdrop.Lens
