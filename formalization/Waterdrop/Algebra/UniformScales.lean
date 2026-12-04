module

public import Waterdrop.Algebra.ScaledResidues
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Uniform complex values and first derivatives of a monic moment solution
on each scale, away from the two limiting poles. -/

@[expose] public noncomputable section

namespace Waterdrop.UniformScales

open Polynomial Lagrange ScaleSeparation ScaledResidues SeparatedMoments Filter
open scoped Polynomial BigOperators Topology Uniformity

/-- Complex pullback of the real quotient on the scale indexed by h. -/
def ratio (n k h : ℕ) (c : ℕ → ℝ) (p : ℝ → ℝ[X]) (τ : ℝ) (z : ℂ) : ℂ :=
  (p τ).eval₂ Complex.ofRealHom ((τ : ℂ)^(n-h)*z) /
    (nodal (Finset.Ico (n-k) n) (fun j ↦ (node n c τ j : ℂ))).eval ((τ : ℂ)^(n-h)*z)

private def b (h j : ℕ) (c : ℕ → ℝ) (τ : ℝ) : ℂ := c j * (τ : ℂ)^(h-j)
private def d (h j : ℕ) (τ : ℝ) : ℂ := (τ : ℂ)^(j-h)
private def denom (h j : ℕ) (c : ℕ → ℝ) (τ : ℝ) (z : ℂ) : ℂ := d h j τ*z-b h j c τ
private def frac (h j : ℕ) (c : ℕ → ℝ) (τ : ℝ) (z : ℂ) : ℂ :=
  b h j c τ / denom h j c τ z
private def slope (h j : ℕ) (c : ℕ → ℝ) (τ : ℝ) (z : ℂ) : ℂ :=
  -(b h j c τ*d h j τ) / denom h j c τ z^2

private theorem continuous_b (h j : ℕ) (c : ℕ → ℝ) : Continuous (b h j c) := by
  unfold b
  fun_prop

private theorem continuous_d (h j : ℕ) : Continuous (d h j) := by
  unfold d
  fun_prop

private theorem continuous_denom (h j : ℕ) (c : ℕ → ℝ) :
    Continuous (fun y : ℝ × ℂ ↦ denom h j c y.1 y.2) :=
  ((continuous_d h j).comp continuous_fst |>.mul continuous_snd).sub
    ((continuous_b h j c).comp continuous_fst)

private theorem denom_at_limit {n h j : ℕ} {c : ℕ → ℝ} (hc : ∀ i < n, c i ≠ 0)
    (hj : j < n) {z : ℂ} (hz : z ≠ 0) (hzc : z ≠ (c h : ℂ)) :
    denom h j c 0 z ≠ 0 := by
  rcases lt_trichotomy j h with hjh | rfl | hhj
  · simp [denom, b, d, Nat.sub_eq_zero_of_le hjh.le, zero_pow (Nat.sub_pos_of_lt hjh).ne', hz]
  · simpa [denom, b, d] using sub_ne_zero.mpr hzc
  · simp [denom, b, d, Nat.sub_eq_zero_of_le hhj.le, zero_pow (Nat.sub_pos_of_lt hhj).ne', hc j hj]

private theorem frac_hasDerivAt {h j : ℕ} {c : ℕ → ℝ} {τ : ℝ} {z : ℂ}
    (hn : denom h j c τ z ≠ 0) : HasDerivAt (frac h j c τ) (slope h j c τ z) z := by
  have hd : HasDerivAt (denom h j c τ) (d h j τ) z := by
    unfold denom
    exact ((hasDerivAt_id' z).const_mul (d h j τ)).sub_const (b h j c τ) |>.congr_deriv (by simp)
  unfold frac slope
  exact ((hasDerivAt_const z (b h j c τ)).div hd hn).congr_deriv (by simp)

/-- Scaling the numerator and denominator of each summand removes all common
powers of τ. The resulting denominator stays nonzero near an admissible point. -/
private theorem normalize {n h j : ℕ} (hh : h < n) (hj : j < n) (c : ℕ → ℝ)
    (τ : ℝ) (z : ℂ) :
    ((τ:ℂ)^(n-h)*z-(node n c τ j : ℂ)) =
      (τ:ℂ)^(n-max h j)*denom h j c τ z ∧
    (node n c τ j : ℂ) = (τ:ℂ)^(n-max h j)*b h j c τ := by
  have eh : (n-h) = (n-max h j)+(j-h) := by omega
  have ej : (n-j) = (n-max h j)+(h-j) := by omega
  simp only [node, Complex.ofReal_mul, Complex.ofReal_pow, eh, ej, pow_add, denom, b, d]
  constructor <;> ring

private theorem residue_map (J : Finset ℕ) (a : ℕ → ℝ) (p : ℝ[X]) (j : ℕ) :
    residue J (fun l ↦ (a l : ℂ)) (p.map Complex.ofRealHom) j = ((residue J a p j : ℝ) : ℂ) := by
  have he : (p.map Complex.ofRealHom).eval (a j : ℂ) = ((p.eval (a j) : ℝ) : ℂ) :=
    eval_map_apply Complex.ofRealHom (a j)
  simp [residue, nodalWeight, he, Complex.ofReal_prod]

private theorem scaled_quotient {n k h : ℕ} (hh : h < n) (c : ℕ → ℝ)
    {p : ℝ → ℝ[X]} {τ : ℝ} (ht : τ ≠ 0) (z : ℂ)
    (hp : (p τ).Monic) (hd : (p τ).natDegree = (Finset.Ico (n-k) n).card)
    (ha : Set.InjOn (node n c τ) (Finset.Ico (n-k) n))
    (hn : ∀ j ∈ Finset.Ico (n-k) n, node n c τ j ≠ 0)
    (hz : ∀ j ∈ Finset.Ico (n-k) n, denom h j c τ z ≠ 0) :
    ratio n k h c p τ z = 1+∑ j ∈ Finset.Ico (n-k) n,
      ((residue (Finset.Ico (n-k) n) (node n c τ) (p τ) j : ℝ) : ℂ)*frac h j c τ z := by
  let J := Finset.Ico (n-k) n
  have ha' : Set.InjOn (fun j ↦ (node n c τ j : ℂ)) J := fun i hi j hj eq ↦
    ha hi hj (Complex.ofReal_injective eq)
  have ht' : (τ : ℂ) ≠ 0 := by exact_mod_cast ht
  have hdiff (j : ℕ) (hj : j ∈ J) : (τ : ℂ)^(n-h)*z - (node n c τ j : ℂ) ≠ 0 := by
    rw [(normalize hh (Finset.mem_Ico.mp hj).2 c τ z).1]
    exact mul_ne_zero (pow_ne_zero _ ht') (hz j hj)
  have eq := quotient J (fun j ↦ (node n c τ j : ℂ)) ((p τ).map Complex.ofRealHom)
    (hp.map _) (by simpa [J] using hd) ha' (fun j hj ↦ by exact_mod_cast hn j hj)
    (fun j hj ↦ sub_ne_zero.mp (hdiff j hj))
  rw [ratio, ← eval_map]
  refine eq.trans (congrArg (1+·) (Finset.sum_congr rfl fun j hj ↦ ?_))
  rw [residue_map]
  congr 1
  obtain ⟨den,num⟩ := normalize hh (Finset.mem_Ico.mp hj).2 c τ z
  rw [den, num, mul_div_mul_left _ _ (pow_ne_zero _ ht')]
  rfl

private theorem uniform_of_joint {F : ℝ → ℂ → ℂ} {q : ℂ} {K : Set ℂ} (hK : IsCompact K)
    (H : ∀ z ∈ K, Tendsto (fun y : ℝ × ℂ ↦ F y.1 y.2)
      ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 z) (𝓝 q)) :
    TendstoUniformlyOn F (fun _ ↦ q) (𝓝[>] (0:ℝ)) K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  have h := (H z hz).mono_left (Filter.prod_mono_right _ (nhdsWithin_le_nhds (s := K)))
  exact (tendsto_const_nhds.prodMk_nhds h).mono_right (nhds_le_uniformity q)

private theorem c1_of_residues {n k h : ℕ} (hh : h < n) {c : ℕ → ℝ} (hc : ∀ i < n, c i ≠ 0)
    (p : ℝ → ℝ[X]) (hdata : ∀ᶠ τ in 𝓝[>] (0:ℝ), (p τ).Monic ∧
      (p τ).natDegree = (Finset.Ico (n-k) n).card ∧ Set.InjOn (node n c τ) (Finset.Ico (n-k) n) ∧
      ∀ j ∈ Finset.Ico (n-k) n, node n c τ j ≠ 0)
    (hx : ∀ j ∈ Finset.Ico (n-k) n, Tendsto
      (fun τ ↦ residue (Finset.Ico (n-k) n) (node n c τ) (p τ) j) (𝓝[>] (0:ℝ)) (𝓝 0))
    {K : Set ℂ} (hK : IsCompact K) (havoids : ∀ z ∈ K, z ≠ 0 ∧ z ≠ (c h : ℂ)) :
    TendstoUniformlyOn (ratio n k h c p) (fun _ ↦ 1) (𝓝[>] (0:ℝ)) K ∧
    TendstoUniformlyOn (fun τ ↦ deriv (ratio n k h c p τ)) (fun _ ↦ 0) (𝓝[>] (0:ℝ)) K := by
  let J := Finset.Ico (n-k) n
  let X := fun τ j ↦ ((residue J (node n c τ) (p τ) j : ℝ) : ℂ)
  let G := fun τ z ↦ 1+∑ j ∈ J, X τ j*frac h j c τ z
  let D := fun τ z ↦ ∑ j ∈ J, X τ j*slope h j c τ z
  have joint (z : ℂ) (hz : z ∈ K) :
      Tendsto (fun y : ℝ × ℂ ↦ ratio n k h c p y.1 y.2) ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 z) (𝓝 1) ∧
      Tendsto (fun y : ℝ × ℂ ↦ deriv (ratio n k h c p y.1) y.2) ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 z) (𝓝 0) := by
    let l := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 z
    have hpair : Tendsto (fun y : ℝ × ℂ ↦ y) l (𝓝 (0,z)) :=
      (tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_snd
    have hX (j : ℕ) (hj : j ∈ J) : Tendsto (fun y : ℝ × ℂ ↦ X y.1 j) l (𝓝 0) := by
      simpa [l, X, J, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ((hx j hj).comp tendsto_fst)
    have hB (j : ℕ) : Tendsto (fun y : ℝ × ℂ ↦ b h j c y.1) l (𝓝 (b h j c 0)) :=
      (continuous_b h j c).continuousAt.tendsto.comp (tendsto_fst.mono_right nhdsWithin_le_nhds)
    have hd (j : ℕ) : Tendsto (fun y : ℝ × ℂ ↦ d h j y.1) l (𝓝 (d h j 0)) :=
      (continuous_d h j).continuousAt.tendsto.comp (tendsto_fst.mono_right nhdsWithin_le_nhds)
    have hden (j : ℕ) : Tendsto (fun y : ℝ × ℂ ↦ denom h j c y.1 y.2) l (𝓝 (denom h j c 0 z)) :=
      (continuous_denom h j c).continuousAt.tendsto.comp hpair
    have hden0 (j : ℕ) (hj : j ∈ J) : denom h j c 0 z ≠ 0 :=
      denom_at_limit hc (Finset.mem_Ico.mp hj).2 (havoids z hz).1 (havoids z hz).2
    have hf (j : ℕ) (hj : j ∈ J) : Tendsto (fun y : ℝ × ℂ ↦ frac h j c y.1 y.2) l (𝓝 (frac h j c 0 z)) :=
      (hB j).div (hden j) (hden0 j hj)
    have hs (j : ℕ) (hj : j ∈ J) : Tendsto (fun y : ℝ × ℂ ↦ slope h j c y.1 y.2) l (𝓝 (slope h j c 0 z)) :=
      ((hB j).mul (hd j)).neg.div ((hden j).pow 2) (pow_ne_zero _ (hden0 j hj))
    have hG : Tendsto (fun y : ℝ × ℂ ↦ G y.1 y.2) l (𝓝 1) := by
      simpa [G] using (tendsto_finsetSum J (fun j hj ↦ (hX j hj).mul (hf j hj))).const_add 1
    have hD : Tendsto (fun y : ℝ × ℂ ↦ D y.1 y.2) l (𝓝 0) := by
      simpa [D] using tendsto_finsetSum J (fun j hj ↦ (hX j hj).mul (hs j hj))
    have hne := J.eventually_all.2 (fun j hj ↦ (hden j).eventually_ne (hden0 j hj))
    have hpos : ∀ᶠ y : ℝ × ℂ in l, 0 < y.1 := tendsto_fst (self_mem_nhdsWithin)
    have hdata' := tendsto_fst (f := 𝓝[>] (0:ℝ)) (g := 𝓝 z) hdata
    have eq : ∀ᶠ y : ℝ × ℂ in l, ratio n k h c p y.1 y.2 = G y.1 y.2 ∧
        deriv (ratio n k h c p y.1) y.2 = D y.1 y.2 := by
      filter_upwards [hne, hpos, hdata'] with y hny hty hpy
      have near : ∀ᶠ v in 𝓝 y.2, ∀ j ∈ J, denom h j c y.1 v ≠ 0 :=
        J.eventually_all.2 fun j hj ↦
          ((continuous_const.mul continuous_id).sub continuous_const :
            Continuous (fun v : ℂ ↦ d h j y.1*v-b h j c y.1)).continuousAt.tendsto.eventually_ne (hny j hj)
      have he (v : ℂ) (hv : ∀ j ∈ J, denom h j c y.1 v ≠ 0) :
          ratio n k h c p y.1 v = G y.1 v :=
        scaled_quotient hh c hty.ne' v hpy.1 hpy.2.1 hpy.2.2.1 hpy.2.2.2 hv
      have hdG : HasDerivAt (G y.1) (D y.1 y.2) y.2 := by
        exact (HasDerivAt.fun_sum fun j hj ↦ (frac_hasDerivAt (hny j hj)).const_mul (X y.1 j)).const_add 1
      have heq : ratio n k h c p y.1 =ᶠ[𝓝 y.2] G y.1 := near.mono he
      exact ⟨he y.2 hny, heq.deriv_eq.trans hdG.deriv⟩
    exact ⟨hG.congr' (eq.mono fun _ hy ↦ hy.1.symm), hD.congr' (eq.mono fun _ hy ↦ hy.2.symm)⟩
  exact ⟨uniform_of_joint hK (fun z hz ↦ (joint z hz).1),
         uniform_of_joint hK (fun z hz ↦ (joint z hz).2)⟩

/-- The values and complex first derivatives of the unique moment solution
converge uniformly on every compact set allowed in Lemma 3.2, on every scale. -/
theorem solution_c1 {n k : ℕ} (hk : k < n) {c : ℕ → ℝ} (hc : ∀ i < n, c i ≠ 0)
    (w : ℝ → ℕ → ℝ) (h : Separated (𝓝[>] (0:ℝ)) (Finset.range n) (node n c) w)
    (u : ℝ → ℝ[X] × ℝ) (hu : ∀ᶠ τ in 𝓝[>] (0:ℝ), Solves n k (node n c τ) (w τ) (u τ))
    {hidx : ℕ} (hh : hidx < n) {K : Set ℂ} (hK : IsCompact K)
    (havoids : ∀ z ∈ K, z ≠ 0 ∧ z ≠ (c hidx : ℂ)) :
    TendstoUniformlyOn (ratio n k hidx c (fun τ ↦ (u τ).1)) (fun _ ↦ 1) (𝓝[>] (0:ℝ)) K ∧
    TendstoUniformlyOn (fun τ ↦ deriv (ratio n k hidx c (fun τ ↦ (u τ).1) τ))
      (fun _ ↦ 0) (𝓝[>] (0:ℝ)) K := by
  let I := Finset.range (n-k)
  let J := Finset.Ico (n-k) n
  have hU : I ∪ J = Finset.range n := by
    ext i
    simp [I, J]
    omega
  have hJ : J.card = k := by simp [J]; omega
  have hi : I.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hij : ∀ i ∈ I, ∀ j ∈ J, i < j := fun i hI j hJ ↦
    (Finset.mem_range.mp hI).trans_le (Finset.mem_Ico.mp hJ).1
  have hsep : Separated (𝓝[>] (0:ℝ)) (I∪J) (node n c) w := hU ▸ h
  apply c1_of_residues hh hc _ _ _ hK havoids
  · filter_upwards [hu, hsep.distinct, hsep.nonzero] with τ hs hd hn
    exact ⟨hs.1, hs.2.1.trans hJ.symm, hd.mono Finset.subset_union_right,
      fun j hj ↦ (hn j (Finset.mem_union_right _ hj)).1⟩
  · intro j hj
    apply residue_tendsto hsep hij hi (fun τ ↦ (u τ).1) (fun τ ↦ (u τ).2) _ hj
    simpa only [hU,hJ,Solves] using hu

/-- A single family, chosen from the signed real data, satisfies the exact
moment conditions, uniqueness, the first omitted moment and all the compact
scale limits simultaneously. The rational specialization is `rational_solution`. -/
theorem separated_node_interpolation {n k : ℕ} (hk : k+2 ≤ n) {c : ℕ → ℝ}
    (hc : ∀ i < n, c i ≠ 0) (w : ℝ → ℕ → ℝ)
    (hw : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ i < n, w τ i ≠ 0)
    (hs : ∀ i j, i < j → j < n →
      (fun τ ↦ w τ i/w τ j) =O[𝓝[>] (0:ℝ)] (fun τ ↦ τ)) :
    ∃ u : ℝ → ℝ[X] × ℝ, (∃ δ > (0:ℝ), ∀ τ ∈ Set.Ioo 0 δ,
        Solves n k (node n c τ) (w τ) (u τ) ∧
        (∀ v, Solves n k (node n c τ) (w τ) v → v = u τ) ∧
        NodeMoments.moment (Finset.range n) (node n c τ)
          (fun i ↦ w τ i*(u τ).1.eval (node n c τ i)-(u τ).2) (k+1) ≠ 0) ∧
      ∀ h < n, ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, z ≠ 0 ∧ z ≠ (c h : ℂ)) →
        TendstoUniformlyOn (ratio n k h c (fun τ ↦ (u τ).1)) (fun _ ↦ 1) (𝓝[>] (0:ℝ)) K ∧
        TendstoUniformlyOn (fun τ ↦ deriv (ratio n k h c (fun τ ↦ (u τ).1) τ))
          (fun _ ↦ 0) (𝓝[>] (0:ℝ)) K := by
  classical
  let S := fun τ ↦ Solves n k (node n c τ) (w τ)
  let u := fun τ ↦ if H : ∃ v, S τ v then H.choose else (0,0)
  have hsep := geometric_separation hc w hw hs
  have hfamily := family_solutions hk hsep
  have hsol : ∀ᶠ τ in 𝓝[>] (0:ℝ), S τ (u τ) := by
    filter_upwards [hfamily] with τ H
    have hex : ∃ v, S τ v := H.1.exists
    change S τ (if H : ∃ v, S τ v then H.choose else (0,0))
    simpa only [dite_eq_left hex] using hex.choose_spec
  have both : ∀ᶠ τ in 𝓝[>] (0:ℝ), S τ (u τ) ∧ (∀ v, S τ v → v = u τ) ∧
      NodeMoments.moment (Finset.range n) (node n c τ)
        (fun i ↦ w τ i*(u τ).1.eval (node n c τ i)-(u τ).2) (k+1) ≠ 0 := by
    filter_upwards [hfamily,hsol] with τ H hτ
    exact ⟨hτ, fun v hv ↦ H.1.unique hv hτ, H.2 _ hτ⟩
  obtain ⟨δ,hδ,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp both
  exact ⟨u, ⟨δ,hδ,fun τ hτ ↦ H hτ⟩, fun h hh K hK havoids ↦
    solution_c1 (by omega) hc w hsep u hsol hh hK havoids⟩

end Waterdrop.UniformScales
