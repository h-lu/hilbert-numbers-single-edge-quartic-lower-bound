module

public import Waterdrop.Pencil.SignedWeights
public import Waterdrop.Algebra.UniformScales
public import Waterdrop.Algebra.FixedNodeValues

/-! The signed interpolation and the two exact degrees in (3.6) for the
actual cleared pencil. q denotes Q−k, so the numerator has degree q+k. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Finset Lagrange Filter ResidueWeights SeparatedMoments
open scoped Polynomial Topology

def InterpolantLimits (n k : ℕ) (p : ℝ → ℝ[X]) : Prop :=
  ∀ h<n, ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, z≠0 ∧ z≠(nodeSign n (h+1):ℂ)) →
    let F := UniformScales.ratio n k h (fun i => nodeSign n (i+1)) p
    TendstoUniformlyOn F (fun _ => 1) (𝓝[>] (0:ℝ)) K ∧
      TendstoUniformlyOn (fun τ => deriv (F τ)) (fun _ => 0) (𝓝[>] (0:ℝ)) K

theorem monomial_interpolant_limits (n : ℕ) : InterpolantLimits n 0 (fun _ => 1) := by
  intro h _ K _ _
  have e (τ : ℝ) : UniformScales.ratio n 0 h (fun i => nodeSign n (i+1)) (fun _ => 1) τ = fun _ => 1 := by
    ext z
    simp [UniformScales.ratio,nodal]
  dsimp only
  rw [show UniformScales.ratio n 0 h (fun i => nodeSign n (i+1)) (fun _ => 1) = fun _ _ => 1 from funext e]
  simp only [deriv_const']
  exact ⟨tendsto_const_nhds.tendstoUniformlyOn_const K,tendsto_const_nhds.tendstoUniformlyOn_const K⟩

def fixedDivisor (n L : ℕ) (τ : ℝ) : ℝ[X] :=
  (nodal (range n) (fixedNode n τ))^L * nodal (markedNodes n) (fixedNode n τ)

def lastCoefficient (n s L : ℕ) (η γ τ : ℝ) (R : ℝ[X]) (G : ℂ[X]) (c : ℝ) : ℝ[X] :=
  (RealAxis.projected (nodal (range n) (fixedNode n τ)) (fixedDivisor n L τ) R
    (fixedPoly n s η γ τ) G c L).coeff (L+1)

/-- Exact identity for every choice of modular inverse and every interpolant,
before deciding whether a logarithmic correction is used. -/
theorem lastCoefficient_eq_top {n s L : ℕ} (hL : 0<L) (q : ℕ) (η γ : ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (p : ℝ[X]) (c : ℝ) {G : ℂ[X]}
    (inv : lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ * G - 1) :
    lastCoefficient n s L η γ τ (X^q*p) G c =
      NodeMoments.top (range n) (fixedNode n τ)
        (fun i => signedWeight n s L q η γ τ i*p.eval (fixedNode n τ i)-c) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  obtain ⟨hv,hr⟩ := fixedPoly_node_conditions n s η γ hτ
  have hsub : markedNodes n ⊆ range n := filter_subset ..
  rw [lastCoefficient,RealAxis.projected_coeff]
  have h := Projection.highest_eq_top hsub (fixedNode_distinct n hτ).1 (X^q*p) (fixedPoly n s η γ τ)
      G c j inv hv hr
  dsimp only at h
  simpa only [fixedDivisor,signedWeight,eval_mul,eval_pow,eval_X,mul_assoc] using h

private theorem inverse_exists {n s L : ℕ} (hL : 0<L) (η γ : ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    ∃ G : ℂ[X], lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ * G - 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  obtain ⟨G,hG,_⟩ := actual_projection n s j η γ hτ
  exact ⟨G,hG⟩

/-- Corrected allocation. One pair (P_k,c) at each scale works for the moment
equalities, the first surviving moment, all fixed-node values, the exact
degree of the highest input coefficient and every compact C¹ estimate. -/
theorem corrected_degree_saving {n L q k : ℕ} (hL : 0<L) (hk : k+2 ≤ n)
    (budget : (L+1)*n + (markedNodes n).card ≤ q) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ (s : ℕ) (γ : ℝ), ∃ u : ℝ → ℝ[X] × ℝ,
      (∀ᶠ τ : ℝ in 𝓝[>] 0,
        let a := fixedNode n τ
        let w := signedWeight n s L q η γ τ
        let p := (u τ).1
        let c := (u τ).2
        let R := X^q*p
        Solves n k a w (u τ) ∧ (∀ v, Solves n k a w v → v = u τ) ∧
        NodeMoments.moment (range n) a (fun i => w i*p.eval (a i)-c) (k+1) ≠ 0 ∧
        R.Monic ∧ R.natDegree = q+k ∧ (∀ i<n, R.eval (a i) ≠ 0) ∧
        (∃ G, lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ * G - 1) ∧
        ∀ G, lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ * G - 1 →
          let V := lastCoefficient n s L η γ τ R G c
          V ≠ 0 ∧ V.natDegree+k+2 = 2*n) ∧
      ∀ i<n, ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, z ≠ 0 ∧ z ≠ (nodeSign n (i+1):ℂ)) →
        let ratio := UniformScales.ratio n k i (fun j => nodeSign n (j+1)) (fun τ => (u τ).1)
        TendstoUniformlyOn ratio (fun _ => 1) (𝓝[>] (0:ℝ)) K ∧
        TendstoUniformlyOn (fun τ => deriv (ratio τ)) (fun _ => 0) (𝓝[>] (0:ℝ)) K := by
  filter_upwards [signedWeight_separation hL budget] with η sep
  intro s γ
  obtain ⟨hw,hs⟩ := sep s γ
  let w := signedWeight n s L q η γ
  have hc : ∀ i<n, nodeSign n (i+1) ≠ 0 := fun i _ => nodeSign_ne n _
  obtain ⟨u,⟨δ,hδ,hu⟩,limits⟩ := UniformScales.separated_node_interpolation hk hc w hw hs
  have event := Filter.Eventually.mono (p := fun τ : ℝ => τ ∈ Set.Ioo 0 δ) (Ioo_mem_nhdsGT hδ) hu
  have retained := FixedNodeValues.retained_fixed_nodes (by omega : k<n) w
    (geometric_separation hc w hw hs) u (event.mono fun τ H => H.1)
  refine ⟨u,?_,limits⟩
  filter_upwards [event,retained,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with τ hτ node interval
  obtain ⟨sol,unique,hn⟩ := hτ
  refine ⟨sol,unique,hn,(monic_X_pow q).mul sol.1,?_,fun i hi => node i hi q,
    inverse_exists hL η γ interval,?_⟩
  · rw [natDegree_X_pow_mul q sol.1.ne_zero,sol.2.1,Nat.add_comm]
  · intro G hinv
    dsimp only
    rw [lastCoefficient_eq_top hL q η γ interval _ _ hinv]
    obtain ⟨nz,degree⟩ := NodeMoments.top_exact_degree _ _ _
      (fun m (hm : m<k+1) => sol.2.2 m (by omega)) hn
    rw [card_range] at degree
    exact ⟨nz,by simpa only [fixedNode,w,Nat.add_assoc,Nat.reduceAdd] using degree⟩

/-- Uncorrected allocation. With the actual monomial R and c=0, the signed
zeroth moment survives and the highest input coefficient has degree 2n−1. -/
theorem uncorrected_degree_saving {n L q : ℕ} (hL : 0<L) (hn : 0<n)
    (budget : (L+1)*n + (markedNodes n).card ≤ q) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ (s : ℕ) (γ : ℝ), ∀ᶠ τ : ℝ in 𝓝[>] 0,
      NodeMoments.moment (range n) (fixedNode n τ) (signedWeight n s L q η γ τ) 0 ≠ 0 ∧
      (∃ G, lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ * G - 1) ∧
      ∀ G, lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ * G - 1 →
        let V := lastCoefficient n s L η γ τ (X^q) G 0
        V ≠ 0 ∧ V.natDegree+1 = 2*n := by
  filter_upwards [signedWeight_separation hL budget] with η sep
  intro s γ
  obtain ⟨hw,hs⟩ := sep s γ
  have data := geometric_separation (fun i (_ : i<n) => nodeSign_ne n (i+1)) _ hw hs
  have total := data.sum_div_last ⟨0,mem_range.mpr hn⟩
  filter_upwards [total.eventually_ne one_ne_zero,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)]
    with τ nonzero interval
  have first : NodeMoments.moment (range n) (fixedNode n τ) (signedWeight n s L q η γ τ) 0 ≠ 0 := by
    simpa only [NodeMoments.moment,pow_zero,mul_one] using (fun h => nonzero (by rw [h,zero_div]))
  refine ⟨first,inverse_exists hL η γ interval,?_⟩
  intro G inv
  have identity := lastCoefficient_eq_top hL q η γ interval 1 0 inv
  simp only [mul_one,eval_one,sub_zero] at identity
  dsimp only
  rw [identity]
  simpa only [Nat.add_zero,card_range] using NodeMoments.top_exact_degree _ _ _
    (fun m (hm : m<0) => (Nat.not_lt_zero _ hm).elim) first

end Waterdrop.Pencil
