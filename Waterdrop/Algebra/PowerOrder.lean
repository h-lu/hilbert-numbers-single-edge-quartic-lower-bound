module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic

/-! Signed leading coefficients of integer powers at a positive scale.
The exponent may be negative, so these rules also cover rational poles. -/

@[expose] public noncomputable section
namespace Waterdrop
open Filter Asymptotics
open scoped Topology

def HasPowerOrder (f : ℝ → ℝ) (d : ℤ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun t => f t / t^d) (𝓝[>] 0) (𝓝 c)

namespace HasPowerOrder
variable {f g : ℝ → ℝ} {d e : ℤ}

theorem congr (hf : HasPowerOrder f d) (h : f =ᶠ[𝓝[>] (0:ℝ)] g) : HasPowerOrder g d := by
  obtain ⟨c,hc,lim⟩ := hf
  exact ⟨c,hc,lim.congr' (h.mono fun t ht => congrArg (· / t^d) ht)⟩

theorem of_limit {c : ℝ} (hc : c ≠ 0) (h : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    HasPowerOrder f 0 := ⟨c,hc,by simpa using h⟩

theorem monomial (d : ℤ) : HasPowerOrder (fun t : ℝ => t^d) d := by
  refine ⟨1,one_ne_zero,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (div_self (zpow_ne_zero _ ht.ne')).symm

theorem mul (hf : HasPowerOrder f d) (hg : HasPowerOrder g e) :
    HasPowerOrder (fun t => f t * g t) (d+e) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨a*b,mul_ne_zero ha hb,(hf.mul hg).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zpow_add₀ ht.ne',div_mul_div_comm]

theorem div (hf : HasPowerOrder f d) (hg : HasPowerOrder g e) :
    HasPowerOrder (fun t => f t / g t) (d-e) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨a/b,div_ne_zero ha hb,(hf.div hg hb).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change (f t/t^d)/(g t/t^e) = (f t / g t)/t^(d-e)
  rw [zpow_sub₀ ht.ne',div_div_div_comm]

theorem pow (hf : HasPowerOrder f d) (k : ℕ) :
    HasPowerOrder (fun t => f t ^ k) (d*k) := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨a^k,pow_ne_zero _ ha,(hf.pow k).congr' ?_⟩
  exact .of_forall fun t => by
    change (f t/t^d)^k = f t^k/t ^ (d*(k:ℤ))
    rw [div_pow,zpow_mul,zpow_natCast]

theorem prod {ι : Type*} (J : Finset ι) (v : ι → ℝ → ℝ) (p : ι → ℤ)
    (h : ∀ i ∈ J, HasPowerOrder (v i) (p i)) :
    HasPowerOrder (fun t => ∏ i ∈ J, v i t) (∑ i ∈ J, p i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using (of_limit (c := 1) one_ne_zero (tendsto_const_nhds (x := (1:ℝ))))
  | insert i J hi ih =>
    simpa [hi] using (h i (by simp)).mul (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)))

theorem eventually_ne (hf : HasPowerOrder f d) : ∀ᶠ t in 𝓝[>] 0, f t ≠ 0 := by
  obtain ⟨_,hc,h⟩ := hf
  filter_upwards [h.eventually_ne hc] with t ht he
  exact ht (by simp [he])

theorem neg (hf : HasPowerOrder f d) : HasPowerOrder (fun t => -f t) d := by
  obtain ⟨c,hc,h⟩ := hf
  exact ⟨-c,neg_ne_zero.mpr hc,by simpa [neg_div] using h.neg⟩

theorem sub_of_ratio (hg : HasPowerOrder g e)
    (ratio : Tendsto (fun t => f t / g t) (𝓝[>] 0) (𝓝 0)) :
    HasPowerOrder (fun t => f t - g t) e := by
  have factor : HasPowerOrder (fun t => f t / g t - 1) 0 :=
    of_limit (c := -1) (by norm_num) (by simpa using ratio.sub_const 1)
  have h := factor.mul hg
  rw [zero_add] at h
  apply h.congr
  filter_upwards [hg.eventually_ne] with t ht
  rw [sub_mul, div_mul_cancel₀ _ ht, one_mul]

theorem isBigO_linear (hf : HasPowerOrder f d) (hd : 1 ≤ d) :
    f =O[𝓝[>] (0:ℝ)] (fun t => t) := by
  obtain ⟨c,_,h⟩ := hf
  have first : f =O[𝓝[>] (0:ℝ)] (fun t => t^d) :=
    isBigO_of_div_tendsto_nhds (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t) hz
      exact (zpow_ne_zero d ht.ne' hz).elim) c h
  apply first.trans
  apply IsBigO.of_bound 1
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))] with t (ht : 0<t) h₁
  have ed : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
  change ‖t^d‖ ≤ 1 * ‖t‖
  rw [one_mul]
  rw [← ed,zpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pow_pos ht _),abs_of_pos ht]
  simpa using pow_le_pow_of_le_one ht.le h₁.le (show 1 ≤ d.toNat by omega)

end HasPowerOrder
end Waterdrop
