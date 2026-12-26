module

public import Mathlib
public import PlanarDynamics.SimpleZeroBrackets

/-! The logarithmic local model at a lens vertex and the passage from
uniform Stokes estimates on the boundary to one rational positive-energy
scale on a finite union of input intervals (pp. 6–7). -/

@[expose] public noncomputable section
namespace Waterdrop.Lens
open Set Filter Real
open scoped Topology

theorem saddle_slice {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    (∫ u in h/c..c, 1/u) = 2*log c-log h := by
  rw [integral_one_div_of_pos (div_pos hh hc) hc,log_div hc.ne' (div_pos hh hc).ne',
    log_div hh.ne' hc.ne']
  ring

private theorem diagonal_deriv {Φ : ℝ × ℝ → ℝ} {σ t : ℝ}
    (d : DifferentiableAt ℝ Φ (σ*t,t)) :
    deriv (fun x => Φ (σ*x,x)) t =
      σ*fderiv ℝ Φ (σ*t,t) (1,0) + fderiv ℝ Φ (σ*t,t) (0,1) := by
  have ht : HasDerivAt (fun x : ℝ => (σ*x,x)) (σ,1) t := by
    simpa using (((hasDerivAt_id t).const_mul σ).prodMk (hasDerivAt_id t))
  have hd := d.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (σ*x,x)) t ht
  have he : ((σ,1) : ℝ × ℝ) = σ • (1,0) + (0,1) := by ext <;> simp
  calc
    _ = fderiv ℝ Φ (σ*t,t) (σ,1) := hd.deriv
    _ = _ := by rw [he,map_add,map_smul]; rfl

private theorem vanishing_log_bound (K : ℝ) :
    Tendsto (fun s : ℝ => s*(2+K+|log s|)) (𝓝[>] 0) (𝓝 0) := by
  have idlim : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have loglim : Tendsto (fun s : ℝ => log s*s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hl := (idlim.mul_const (2+K)).add loglim.abs
  simp only [zero_mul,abs_zero,add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simp [abs_mul,abs_of_pos hs]
  ring

/-- Quantitative Stokes hypotheses use only the selected compact windows.
The conclusions include the chain-rule term on the diagonal, and σ is
rational and common to all t. -/
theorem rational_diagonal {a b hc C : ℝ} {K : Set ℝ} (ha : 0 < a) (hab : a ≤ b)
    (inside : K ⊆ Icc a b) (hC : 0 ≤ C) (hhc : 0 < hc) (Φ : ℝ × ℝ → ℝ)
    (bounds : ∀ t ∈ K, ∀ h ∈ Ioo 0 hc,
      DifferentiableAt ℝ Φ (h,t) ∧
      |Φ (h,t)-Φ (0,t)| ≤ C*h*(2+|log h|) ∧
      |fderiv ℝ Φ (h,t) (0,1) - deriv (fun x => Φ (0,x)) t| ≤ C*h*(2+|log h|) ∧
      |fderiv ℝ Φ (h,t) (1,0)| ≤ C*(1+|log h|)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : ℚ, 0 < σ ∧ ∀ t ∈ K, (σ:ℝ)*t ∈ Ioo 0 hc ∧
      |Φ ((σ:ℝ)*t,t)-Φ (0,t)| < δ ∧
      |deriv (fun x => Φ ((σ:ℝ)*x,x)) t - deriv (fun x => Φ (0,x)) t| < δ := by
  let L := |log a|+|log b|
  let error := fun s : ℝ => s*(2+L+|log s|)
  have hL : 0 ≤ L := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hb := ha.trans_le hab
  have lim : Tendsto (fun s => (C+C*b)*error s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (vanishing_log_bound L).const_mul (C+C*b)
  have small : ∀ᶠ s : ℝ in 𝓝[>] 0, s < hc/b ∧ (C+C*b)*error s < δ :=
    ((gt_mem_nhds (div_pos hhc hb)).filter_mono nhdsWithin_le_nhds).and (lim (gt_mem_nhds hδ))
  obtain ⟨e,he,he'⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp small
  obtain ⟨σ,hσ,heσ⟩ := exists_rat_btwn he
  have hs := he' (show (σ:ℝ) ∈ Ioo 0 e from ⟨hσ,heσ⟩)
  refine ⟨σ,by exact_mod_cast hσ,?_⟩
  intro t ht
  have ht' := inside ht
  have htpos := ha.trans_le ht'.1
  have henergy : (σ:ℝ)*t ∈ Ioo 0 hc :=
    ⟨mul_pos hσ htpos, (mul_le_mul_of_nonneg_left ht'.2 hσ.le).trans_lt ((lt_div_iff₀ hb).mp hs.1)⟩
  obtain ⟨hd,hv,htd,hhd⟩ := bounds t ht _ henergy
  have hlog : |log t| ≤ L := by
    have lower := log_le_log ha ht'.1
    have upper := log_le_log htpos ht'.2
    apply abs_le.mpr
    dsimp [L]
    constructor <;> linarith [neg_abs_le (log a),le_abs_self (log b),abs_nonneg (log a),abs_nonneg (log b)]
  have logscale : |log ((σ:ℝ)*t)| ≤ L + |log (σ:ℝ)| := by
    rw [log_mul hσ.ne' htpos.ne']
    exact (abs_add_le ..).trans (by linarith)
  have herror : 0 ≤ error σ := by dsimp [error]; positivity
  have base : C*((σ:ℝ)*t)*(2+|log ((σ:ℝ)*t)|) ≤ C*b*error σ := by
    dsimp [error]
    calc
      _ ≤ C*((σ:ℝ)*b)*(2+(L+|log (σ:ℝ)|)) := by gcongr; exact ht'.2
      _ = _ := by ring
  have drift : (σ:ℝ)*(C*(1+|log ((σ:ℝ)*t)|)) ≤ C*error σ := by
    dsimp [error]
    calc
      _ ≤ (σ:ℝ)*(C*(2+(L+|log (σ:ℝ)|))) := by gcongr; linarith
      _ = _ := by ring
  refine ⟨henergy, (hv.trans base).trans_lt (lt_of_le_of_lt ?_ hs.2),?_⟩
  · nlinarith [mul_nonneg hC herror]
  · rw [diagonal_deriv hd,add_sub_assoc]
    apply (abs_add_le ..).trans_lt
    rw [abs_mul,abs_of_pos hσ]
    calc
      _ ≤ C*error σ + C*b*error σ := add_le_add
        ((mul_le_mul_of_nonneg_left hhd hσ.le).trans drift) (htd.trans base)
      _ = (C+C*b)*error σ := by ring
      _ < δ := hs.2

/-- A boundary variation with signed simple-zero brackets produces
distinct simple zeros at positive *energies* h=σt. The slope here is that
of the physical first variation h ↦ Φ(h,h/σ). -/
theorem positive_energy_zeros_with_window {ι : Type*} {a b hc C : ℝ} {K : Set ℝ}
    (ha : 0 < a) (hab : a ≤ b) (inside : K ⊆ Icc a b) (hC : 0 ≤ C) (hhc : 0 < hc)
    (Φ : ℝ × ℝ → ℝ) {p : ι → ℝ} (B : PlanarDynamics.SignedBrackets (fun x => Φ (0,x)) a b p)
    (cover : ∀ i, Icc (B.left i) (B.right i) ⊆ K)
    (bounds : ∀ t ∈ K, ∀ h ∈ Ioo 0 hc,
      DifferentiableAt ℝ Φ (h,t) ∧
      |Φ (h,t)-Φ (0,t)| ≤ C*h*(2+|log h|) ∧
      |fderiv ℝ Φ (h,t) (0,1) - deriv (fun x => Φ (0,x)) t| ≤ C*h*(2+|log h|) ∧
      |fderiv ℝ Φ (h,t) (1,0)| ≤ C*(1+|log h|)) :
    ∃ σ : ℚ, 0 < σ ∧
      (∀ t ∈ K, (σ:ℝ)*t ∈ Ioo 0 hc ∧
        |Φ ((σ:ℝ)*t,t)-Φ (0,t)| < B.margin/2 ∧
        |deriv (fun x => Φ ((σ:ℝ)*x,x)) t-deriv (fun x => Φ (0,x)) t| < B.margin/2) ∧
      ∃ H : ι → ℝ, Function.Injective H ∧ ∀ i,
      H i ∈ Ioo 0 hc ∧ H i / (σ:ℝ) ∈ Ioo (B.left i) (B.right i) ∧
      Φ (H i,H i/(σ:ℝ)) = 0 ∧ deriv (fun h => Φ (h,h/(σ:ℝ))) (H i) ≠ 0 := by
  obtain ⟨σ,hs,good⟩ := rational_diagonal ha hab inside hC hhc Φ bounds (half_pos B.positive)
  have hσ : (0:ℝ) < σ := by exact_mod_cast hs
  let near := B.perturb (g := fun t => Φ ((σ:ℝ)*t,t))
    (fun i x hx => (good x (cover i hx)).2.1) (fun i x hx => (good x (cover i hx)).2.2)
  have dif (x : ℝ) (hx : x ∈ K) : DifferentiableAt ℝ (fun t => Φ ((σ:ℝ)*t,t)) x :=
    (bounds x hx _ (good x hx).1).1.comp (f := fun t : ℝ => ((σ:ℝ)*t,t)) x (by fun_prop)
  obtain ⟨q,inj,hq⟩ := near.simple_zeros
    (fun i x hx => (dif x (cover i hx)).continuousAt.continuousWithinAt)
  refine ⟨σ,hs,good,fun i => (σ:ℝ)*q i,fun i j eq => inj (mul_left_cancel₀ hσ.ne' eq),?_⟩
  intro i
  have hi : q i ∈ Ioo (B.left i) (B.right i) := (hq i).1
  have hK := cover i (Ioo_subset_Icc_self hi)
  dsimp only
  rw [mul_div_cancel_left₀ _ hσ.ne']
  refine ⟨(good _ hK).1,hi,(hq i).2.1,?_⟩
  let g := fun t => Φ ((σ:ℝ)*t,t)
  have arg : HasDerivAt (fun h : ℝ => h/(σ:ℝ)) (1/(σ:ℝ)) ((σ:ℝ)*q i) := (hasDerivAt_id _).div_const _
  have D := (dif _ hK).hasDerivAt
  change HasDerivAt g (deriv g (q i)) (q i) at D
  have eq : (σ:ℝ)*q i/(σ:ℝ) = q i := mul_div_cancel_left₀ _ hσ.ne'
  have D' : HasDerivAt g (deriv g (q i)) ((σ:ℝ)*q i/(σ:ℝ)) := eq.symm ▸ D
  have chain := D'.comp ((σ:ℝ)*q i) arg
  have same : (g ∘ (fun h : ℝ => h/(σ:ℝ))) = fun h => Φ (h,h/(σ:ℝ)) := by
    funext h
    simp [g,mul_div_cancel₀ _ hσ.ne']
  rw [same] at chain
  rw [chain.deriv]
  exact mul_ne_zero (hq i).2.2 (one_div_ne_zero hσ.ne')

/-- Projection to the simple positive energies and their bracket locations. -/
theorem positive_energy_zeros {ι : Type*} {a b hc C : ℝ} {K : Set ℝ}
    (ha : 0 < a) (hab : a ≤ b) (inside : K ⊆ Icc a b) (hC : 0 ≤ C) (hhc : 0 < hc)
    (Φ : ℝ × ℝ → ℝ) {p : ι → ℝ} (B : PlanarDynamics.SignedBrackets (fun x => Φ (0,x)) a b p)
    (cover : ∀ i, Icc (B.left i) (B.right i) ⊆ K)
    (bounds : ∀ t ∈ K, ∀ h ∈ Ioo 0 hc,
      DifferentiableAt ℝ Φ (h,t) ∧
      |Φ (h,t)-Φ (0,t)| ≤ C*h*(2+|log h|) ∧
      |fderiv ℝ Φ (h,t) (0,1) - deriv (fun x => Φ (0,x)) t| ≤ C*h*(2+|log h|) ∧
      |fderiv ℝ Φ (h,t) (1,0)| ≤ C*(1+|log h|)) :
    ∃ σ : ℚ, 0 < σ ∧ ∃ H : ι → ℝ, Function.Injective H ∧ ∀ i,
      H i ∈ Ioo 0 hc ∧ H i / (σ:ℝ) ∈ Ioo (B.left i) (B.right i) ∧
      Φ (H i,H i/(σ:ℝ)) = 0 ∧ deriv (fun h => Φ (h,h/(σ:ℝ))) (H i) ≠ 0 := by
  obtain ⟨σ,hs,_,levels⟩ := positive_energy_zeros_with_window ha hab inside hC hhc Φ B cover bounds
  exact ⟨σ,hs,levels⟩

end Waterdrop.Lens
