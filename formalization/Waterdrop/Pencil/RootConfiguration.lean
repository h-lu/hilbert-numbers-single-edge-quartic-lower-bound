module

public import Waterdrop.Pencil.OuterRoots

/-! Simultaneous simplicity, separation and exhaustion on the full compact
input interval [0,1/2]. The positive scale threshold works for every input. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Finset Set Filter Complex Polynomial
open scoped Topology Polynomial

theorem limitingNode_ne_zero {n i : ℕ} {η : ℝ} (hη : 0<η) (t : ℝ) :
    limitingNode n i η t ≠ 0 :=
  div_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr (nodeSign_ne n _)) (sub_ne_zero.mpr (real_ne_platform hη n i t)))
    (sub_ne_zero.mpr (real_ne_platform hη n (i+1) t))

private theorem separate_pair {n s i j : ℕ} (hij : i<j) (hj : j<n) {η : ℝ} (hη : 0<η) (γ t : ℝ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0,t), q.1 ≠ 0 → movingPole n s i η γ q.1 q.2 ≠ movingPole n s j η γ q.1 q.2 := by
  let v := fun i (q : ℝ × ℝ) => movingValue n s i η γ q.1 q.2
  have c (i : ℕ) (hi : i<n) : ContinuousAt (v i) (0,t) := (movingValue_smooth hi hη γ t).continuousAt
  have ct : ContinuousAt (fun q : ℝ × ℝ => (q.1:ℂ)^(j-i)*v i q - v j q) (0,t) :=
    (((continuous_ofReal.continuousAt.comp continuousAt_fst).pow _).mul (c i (hij.trans hj))).sub (c j hj)
  have nz : ((0:ℝ):ℂ)^(j-i)*v i (0,t) - v j (0,t) ≠ 0 := by
    simp only [ofReal_zero,zero_pow (by omega : j-i ≠ 0),zero_mul,zero_sub,neg_ne_zero,v]
    rw [movingValue_zero hj hη γ t]
    exact limitingNode_ne_zero hη t
  filter_upwards [ct.eventually_ne nz] with q different hq eq
  have powers : n-i = n-j+(j-i) := by omega
  simp only [movingPole,powers,pow_add,mul_assoc] at eq
  exact different (sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero _ (ofReal_ne_zero.mpr hq)) eq))

/-- All node-scale roots and a disjoint set of s simple lower roots, with an
exact characterization of every zero of the polynomial. -/
structure RootConfiguration (n s : ℕ) (η γ τ t : ℝ) : Prop where
  moving_simple : ∀ i<n, (pencilAt n s η γ τ t).IsRoot (movingPole n s i η γ τ t) ∧
    (pencilAt n s η γ τ t).derivative.eval (movingPole n s i η γ τ t) ≠ 0
  moving_smooth : ∀ i<n, ContDiffAt ℝ 1 (fun q : ℝ × ℝ => movingValue n s i η γ q.1 q.2) (τ,t)
  distinct : Set.InjOn (fun i => movingPole n s i η γ τ t) (Finset.range n)
  outer : ∃ S : Finset ℂ, S.card = s ∧
    (∀ z ∈ S, (pencilAt n s η γ τ t).IsRoot z ∧ (pencilAt n s η γ τ t).derivative.eval z ≠ 0 ∧
      z.im < 0 ∧ ∀ i<n, z ≠ movingPole n s i η γ τ t) ∧
    ∀ z, (pencilAt n s η γ τ t).IsRoot z ↔ (∃ i<n, movingPole n s i η γ τ t = z) ∨ z ∈ S

/-- Uniform root classification for the actual pencil on [0,1/2], including
all windows and zero input. One positive scale neighborhood suffices. -/
theorem uniform_configuration (n : ℕ) {s : ℕ} (hs : 0<s) {η : ℝ} (hη : 0<η) :
    ∃ γ₀ > (0:ℝ), ∀ γ ∈ Ioo 0 γ₀, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0:ℝ) (1/2),
      RootConfiguration n s η γ τ t := by
  have top : 0 < (platform n η n).im := mul_pos hη (height_pos n n)
  obtain ⟨γ₀,hγ₀,tails⟩ := tail_simple_below (s-1) top (R := 1/2) (by norm_num)
  refine ⟨γ₀,hγ₀,?_⟩
  intro γ hγ
  have localRoots (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) :
      ∀ᶠ q : ℝ × ℝ in 𝓝 (0,t), q.1 ≠ 0 → RootConfiguration n s η γ q.1 q.2 := by
    have pair (i : ℕ) (hi : i ∈ range n) (j : ℕ) (hj : j ∈ range n) :
        ∀ᶠ q : ℝ × ℝ in 𝓝 (0,t), q.1 ≠ 0 → i≠j →
          movingPole n s i η γ q.1 q.2 ≠ movingPole n s j η γ q.1 q.2 := by
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact (separate_pair lt (mem_range.mp hj) hη γ t).mono fun _ v hq _ => v hq
      · exact .of_forall fun _ _ h => (h rfl).elim
      · exact (separate_pair gt (mem_range.mp hi) hη γ t).mono fun _ v hq _ => (v hq).symm
    have sep := (Finset.range n).eventually_all.mpr fun i hi => (Finset.range n).eventually_all.mpr (pair i hi)
    have mov := (Finset.range n).eventually_all.mpr fun i hi => movingPole_germ (s := s) (mem_range.mp hi) hη γ t
    have smooth := (Finset.range n).eventually_all.mpr fun i hi =>
      (movingValue_smooth (s := s) (mem_range.mp hi) hη γ t).eventually (by simp)
    have tail := outer_roots_germ (n := n) hs hη hγ.1.ne' t (tails γ hγ t (by simpa only [abs_of_nonneg ht.1] using ht.2))
    filter_upwards [sep,mov,smooth,tail] with q different good sm tail hq
    let w := fun i => movingPole n s i η γ q.1 q.2
    let p := pencilAt n s η γ q.1 q.2
    have inj : Set.InjOn w (Finset.range n) := fun i hi j hj eq => by
      by_contra ne
      exact different i hi j hj hq ne eq
    obtain ⟨S,card,lower⟩ := tail
    have dis : Disjoint ((Finset.range n).image w) S := by
      apply Finset.disjoint_left.mpr
      rintro z hz hzS
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (lower _ hzS).2.2.2 i (mem_range.mp hi) rfl
    have deg : p.natDegree = n+s := (pencil_degree n hs _ _ (ofReal_ne_zero.mpr hγ.1.ne') q.1 q.2).1
    have nonzero : p ≠ 0 := by intro eq; rw [eq,natDegree_zero] at deg; omega
    have count : (((Finset.range n).image w) ∪ S).card = n+s := by
      rw [card_union_of_disjoint dis,card_image_of_injOn inj,card_range,card]
    have every := SimpleRoots.exhaust nonzero ((Finset.range n).image w ∪ S) (by
      intro z hz
      rcases mem_union.mp hz with node|out
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp node
        exact (good i hi hq).1
      · exact (lower z out).1) (by rw [count,deg])
    refine ⟨fun i hi => good i (mem_range.mpr hi) hq,fun i hi => sm i (mem_range.mpr hi),inj,S,card,lower,?_⟩
    simpa only [Finset.mem_union,Finset.mem_image,Finset.mem_range,w,p] using every
  have all : ∀ᶠ τ in 𝓝 (0:ℝ), ∀ t ∈ Icc (0:ℝ) (1/2), τ ≠ 0 → RootConfiguration n s η γ τ t :=
    isCompact_Icc.eventually_forall_of_forall_eventually (P := fun τ t => τ ≠ 0 → RootConfiguration n s η γ τ t) localRoots
  filter_upwards [all.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with τ hτ (pos : 0<τ)
  exact fun t ht => hτ t ht pos.ne'

end Waterdrop.Pencil
