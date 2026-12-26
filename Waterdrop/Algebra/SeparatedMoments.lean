module

public import Waterdrop.Algebra.ScaleSeparation

/-! The existence, uniqueness, rational descent, and first omitted moment in
Lemma 3.2. Indices `0,…,n-1` correspond to the manuscript indices `1,…,n`. -/

@[expose] public noncomputable section

namespace Waterdrop.SeparatedMoments

open Polynomial Filter Asymptotics CenteredMoments ScaleSeparation
open scoped Polynomial BigOperators Topology

variable {β : Type*} {l : Filter β}

/-- The unscaled algebraic conditions of (3.4) for one pair. -/
def Solves {K : Type*} [Field K] (n k : ℕ) (a w : ℕ → K) (u : K[X] × K) : Prop :=
  u.1.Monic ∧ u.1.natDegree = k ∧
  ∀ m ≤ k, NodeMoments.moment (Finset.range n) a (fun i ↦ w i*u.1.eval (a i)-u.2) m = 0

theorem range_nondegenerate {n k : ℕ} (hk : k < n) {a w : β → ℕ → ℝ}
    (h : Separated l (Finset.range n) a w) :
    ∀ᶠ t in l, Nondegenerate (Finset.range n) (a t) (w t) k := by
  let I := Finset.range (n-k)
  let J := Finset.Ico (n-k) n
  have hU : I ∪ J = Finset.range n := by
    ext i
    simp [I, J]
    omega
  have hJ : J.card = k := by simp [J]; omega
  have hi : I.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hij : ∀ i ∈ I, ∀ j ∈ J, i < j := by
    intro i hi j hj
    exact (Finset.mem_range.mp hi).trans_le (Finset.mem_Ico.mp hj).1
  have hh : Separated l (I∪J) a w := hU ▸ h
  simpa only [hU, hJ] using eventually_nondegenerate hh hij hi

/-- Simultaneous algebraic statements of the separated-node lemma, for any
parameter describing the common hierarchy. -/
theorem family_solutions {n k : ℕ} (hk : k+2 ≤ n) {a w : β → ℕ → ℝ}
    (h : Separated l (Finset.range n) a w) :
    ∀ᶠ t in l, (∃! u, Solves n k (a t) (w t) u) ∧
      ∀ u, Solves n k (a t) (w t) u →
        NodeMoments.moment (Finset.range n) (a t)
          (fun i ↦ w t i*u.1.eval (a t i)-u.2) (k+1) ≠ 0 := by
  have hs : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  filter_upwards [range_nondegenerate (k := k) (by omega) h,
    range_nondegenerate (k := k+1) (by omega) h] with t h₀ h₁
  exact ⟨existsUnique_of_nondegenerate _ hs _ _ k h₀, fun u hu ↦
    next_moment_ne_zero _ hs _ _ hu.1 hu.2.1 hu.2.2 h₁⟩

/-- The translated index `i` has spatial scale `τ^(n-i)`. -/
def node (n : ℕ) (c : ℕ → ℝ) (τ : ℝ) (i : ℕ) : ℝ := c i * τ^(n-i)

theorem node_separation {n : ℕ} {c : ℕ → ℝ} (hc : ∀ i < n, c i ≠ 0)
    {i j : ℕ} (hij : i < j) (hj : j < n) :
    Tendsto (fun τ ↦ node n c τ i / node n c τ j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hdis : (n-i) = (n-j)+(j-i) := by omega
  have he : 0 < j-i := by omega
  have hi : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun τ : ℝ ↦ c i/c j * τ^(j-i)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow he.ne'] using (hi.pow (j-i)).const_mul (c i/c j)
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hn : τ ≠ 0 := (show 0 < τ from hτ).ne'
  simp only [node, hdis, pow_add]
  field_simp [hn, hc j hj]

theorem geometric_separation {n : ℕ} {c : ℕ → ℝ} (hc : ∀ i < n, c i ≠ 0)
    (w : ℝ → ℕ → ℝ) (hw : ∀ᶠ τ in 𝓝[>] 0, ∀ i < n, w τ i ≠ 0)
    (hsep : ∀ i j, i < j → j < n →
      (fun τ ↦ w τ i / w τ j) =O[𝓝[>] (0:ℝ)] (fun τ ↦ τ)) :
    Separated (𝓝[>] (0:ℝ)) (Finset.range n) (node n c) w := by
  constructor
  · filter_upwards [self_mem_nhdsWithin, hw] with τ hτ hn
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact ⟨mul_ne_zero (hc i hi') (pow_ne_zero _ (show 0 < τ from hτ).ne'), hn i hi'⟩
  · intro i _ j hj he
    exact node_separation hc he (Finset.mem_range.mp hj)
  · intro i _ j hj he
    exact (hsep i j he (Finset.mem_range.mp hj)).trans_tendsto
      (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- Lemma 3.2 with a single positive threshold, the actual powers of `τ`,
arbitrary signed real weights of the stated relative order, and the next
moment proved different from zero. -/
theorem separated_real_nodes {n k : ℕ} (hk : k+2 ≤ n) {c : ℕ → ℝ}
    (hc : ∀ i < n, c i ≠ 0) (w : ℝ → ℕ → ℝ)
    (hw : ∀ᶠ τ in 𝓝[>] 0, ∀ i < n, w τ i ≠ 0)
    (hsep : ∀ i j, i < j → j < n →
      (fun τ ↦ w τ i / w τ j) =O[𝓝[>] (0:ℝ)] (fun τ ↦ τ)) :
    ∃ δ > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 δ,
      (∃! u, Solves n k (node n c τ) (w τ) u) ∧
      ∀ u, Solves n k (node n c τ) (w τ) u →
        NodeMoments.moment (Finset.range n) (node n c τ)
          (fun i ↦ w τ i*u.1.eval (node n c τ i)-u.2) (k+1) ≠ 0 := by
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp
    (family_solutions hk (geometric_separation hc w hw hsep))

@[simp] private theorem eval_rational (p : ℚ[X]) (x : ℚ) :
    (p.map (Rat.castHom ℝ)).eval (x : ℝ) = ↑(p.eval x) :=
  eval_map_apply (Rat.castHom ℝ) x

private theorem cast_operator (s : Finset ℕ) (a w : ℕ → ℚ) (k : ℕ) (p : ℚ[X]) (j : Fin k) :
    operator s (fun i ↦ (a i : ℝ)) (fun i ↦ (w i : ℝ)) k (p.map (Rat.castHom ℝ)) j =
      ↑(operator s a w k p j) := by
  simp [operator, mean, Rat.cast_sum]

/-- At rational data the inverse finite linear system has a rational solution.
Its real image is the unique real solution. -/
theorem rational_solution {n k : ℕ} (hn : 0 < n) (a w : ℕ → ℚ)
    (h : Nondegenerate (Finset.range n) (fun i ↦ (a i : ℝ)) (fun i ↦ (w i : ℝ)) k) :
    ∃ u : ℚ[X] × ℚ, Solves n k a w u ∧
      ∀ v, Solves n k (fun i ↦ (a i : ℝ)) (fun i ↦ (w i : ℝ)) v →
        v = (u.1.map (Rat.castHom ℝ), (u.2 : ℝ)) := by
  let s := Finset.range n
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
  have hq : Nondegenerate s a w k := by
    intro p hp hz
    have he := h (p.map (Rat.castHom ℝ)) (by simpa [s] using hp) (by
      funext j
      rw [cast_operator, show operator (Finset.range n) a w k p = 0 from hz]
      simp)
    exact (Polynomial.map_eq_zero_iff (Rat.castHom ℝ).injective).1 he
  obtain ⟨u, hu, _⟩ := existsUnique_of_nondegenerate s hs a w k hq
  refine ⟨u, hu, ?_⟩
  have hc : Solves n k (fun i ↦ (a i : ℝ)) (fun i ↦ (w i : ℝ))
      (u.1.map (Rat.castHom ℝ), (u.2 : ℝ)) := by
    refine ⟨hu.1.map _, by simpa using hu.2.1, ?_⟩
    intro i hi
    have e := congrArg (Rat.cast : ℚ → ℝ) (hu.2.2 i hi)
    simpa [s, NodeMoments.moment] using e
  have hU := existsUnique_of_nondegenerate _ hs _ _ k h
  exact fun v hv ↦ hU.unique hv hc

end Waterdrop.SeparatedMoments
