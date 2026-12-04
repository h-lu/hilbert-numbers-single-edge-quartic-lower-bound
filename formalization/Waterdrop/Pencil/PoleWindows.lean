module

public import Waterdrop.Pencil.ContourSelection
public import Waterdrop.Pencil.RootConfiguration
public import Waterdrop.Pencil.Projection
public import Waterdrop.Pencil.Windows

/-! Lemma 2.1 for the actual pencil on the full continuum of all real input
windows and at zero. The contour width and the final scale bound are common. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Complex Set Filter
open scoped Topology

def windowInputs (n : ℕ) (η R : ℝ) : Set ℝ :=
  insert 0 (⋃ j : Fin (n+1), (windowInput n j η) '' Icc (-R) R)

theorem windowInputs_compact (n : ℕ) (η R : ℝ) : IsCompact (windowInputs n η R) := by
  apply IsCompact.insert
  exact isCompact_iUnion fun j => isCompact_Icc.image (by unfold windowInput; fun_prop)

theorem windowInputs_mem {n j : ℕ} (hj : j≤n) (η : ℝ) {R u : ℝ} (hu : |u|≤R) :
    windowInput n j η u ∈ windowInputs n η R :=
  mem_insert_of_mem _ (mem_iUnion.mpr ⟨⟨j,by omega⟩,u,abs_le.mp hu,rfl⟩)

/-- The configurations in all the windows, with the actual zero-input
polynomial and the precise set of enclosed zeros at each real input. -/
structure WindowRoots (n s : ℕ) (η γ τ R : ℝ) (K : ℚ) : Prop where
  configuration : ∀ t ∈ Icc (0:ℝ) (1/2), RootConfiguration n s η γ τ t
  fixed_below : ∀ z, (fixedPoly n s η γ τ).IsRoot z → z.im < 0
  location : ∀ j≤n, ∀ u : ℝ, |u|≤R → ∀ i<n,
    let w := movingPole n s i η γ τ (windowInput n j η u)
    if i+1 ∉ Allocation.marked n ∧ i≤j then w ∈ teardropInterior K else w.im < 0
  enclosed : ∀ j≤n, ∀ u : ℝ, |u|≤R → ∀ z,
    let t := windowInput n j η u
    (pencilAt n s η γ τ t).IsRoot z ∧ z ∈ teardropInterior K ↔
      ∃ i<n, i+1 ∉ Allocation.marked n ∧ i≤j ∧ movingPole n s i η γ τ t = z

private theorem enclosures {n s : ℕ} {η γ τ t : ℝ} {K : ℚ} {active : ℕ → Prop} [DecidablePred active]
    (C : RootConfiguration n s η γ τ t)
    (loc : ∀ i<n, if active i then movingPole n s i η γ τ t ∈ teardropInterior K
      else (movingPole n s i η γ τ t).im < 0) (z : ℂ) :
    (pencilAt n s η γ τ t).IsRoot z ∧ z ∈ teardropInterior K ↔
      ∃ i<n, active i ∧ movingPole n s i η γ τ t = z := by
  obtain ⟨S,_,lower,every⟩ := C.outer
  constructor
  · rintro ⟨hz,inside⟩
    have upper : 0<z.im := inside.1.1
    rcases (every z).mp hz with ⟨i,hi,rfl⟩ | out
    · by_cases a : active i
      · exact ⟨i,hi,a,rfl⟩
      · exact (upper.asymm (by simpa [a] using loc i hi)).elim
    · exact (upper.asymm (lower z out).2.2.1).elim
  · rintro ⟨i,hi,a,rfl⟩
    exact ⟨(C.moving_simple i hi).1,by simpa [a] using loc i hi⟩

/-- Uniform C¹ limits in the paper's affine window coordinate, including
both endpoints. The scale approaches zero through positive real values. -/
theorem window_C1 {n s i : ℕ} (hi : i<n) {η : ℝ} (hη : 0<η) (γ R : ℝ) (j : ℕ) :
    let g := windowInput n j η
    TendstoUniformlyOn (fun τ u => movingValue n s i η γ τ (g u))
      (fun u => limitingNode n i η (g u)) (𝓝[>] (0:ℝ)) (Icc (-R) R) ∧
    TendstoUniformlyOn (fun τ => deriv (fun u => movingValue n s i η γ τ (g u)))
      (deriv (fun u => limitingNode n i η (g u))) (𝓝[>] (0:ℝ)) (Icc (-R) R) := by
  have sm : ContDiff ℝ 1 (windowInput n j η) := by unfold windowInput; fun_prop
  obtain ⟨val,dif⟩ := uniform_moving_limit (s := s) hi hη γ _ sm (K := Icc (-R) R) isCompact_Icc
  exact ⟨(val.tendstoUniformlyOnFilter.mono_left nhdsWithin_le_nhds).tendstoUniformlyOn,
    (dif.tendstoUniformlyOnFilter.mono_left nhdsWithin_le_nhds).tendstoUniformlyOn⟩

/-- One error threshold simultaneously controls both C¹ errors in every
window coordinate and the actual real-input derivative at t=0. -/
theorem all_window_C1 {n s : ℕ} {η : ℝ} (hη : 0<η) (γ R : ℝ) (ε : ℝ) (hε : 0<ε) :
    let close := fun i (g : ℝ → ℝ) τ u =>
      dist (limitingNode n i η (g u)) (movingValue n s i η γ τ (g u)) < ε ∧
      dist (deriv (fun v => limitingNode n i η (g v)) u)
        (deriv (fun v => movingValue n s i η γ τ (g v)) u) < ε
    ∃ δ > (0:ℝ), ∀ τ ∈ Ioo 0 δ, ∀ i<n, close i id τ 0 ∧
      ∀ j≤n, ∀ u : ℝ, |u|≤R → close i (windowInput n j η) τ u := by
  let close := fun (i : ℕ) (g : ℝ → ℝ) (τ u : ℝ) =>
    dist (limitingNode n i η (g u)) (movingValue n s i η γ τ (g u)) < ε ∧
    dist (deriv (fun v => limitingNode n i η (g v)) u)
      (deriv (fun v => movingValue n s i η γ τ (g v)) u) < ε
  have estimates (i : ℕ) (hi : i<n) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (T : Set ℝ) (c : IsCompact T) :
      ∀ᶠ τ : ℝ in 𝓝 (0:ℝ), ∀ u ∈ T, close i g τ u := by
    obtain ⟨v,d⟩ := uniform_moving_limit (s := s) hi hη γ g hg c
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp v ε hε,Metric.tendstoUniformlyOn_iff.mp d ε hε]
      with τ hv hd u hu
    exact ⟨hv u hu,hd u hu⟩
  have label (i : ℕ) (hi : i<n) : ∀ᶠ τ : ℝ in 𝓝 (0:ℝ), close i id τ 0 ∧
      ∀ j≤n, ∀ u : ℝ, |u|≤R → close i (windowInput n j η) τ u := by
    have window (j : ℕ) (_ : j ∈ Finset.range (n+1)) := estimates i hi (windowInput n j η)
      (by unfold windowInput; fun_prop) (Icc (-R) R) isCompact_Icc
    filter_upwards [estimates i hi id contDiff_id {0} isCompact_singleton,
      (Finset.range (n+1)).eventually_all.mpr window] with τ zero windows
    exact ⟨zero 0 (mem_singleton 0),fun j hj u hu => windows j (Finset.mem_range.mpr (by omega)) u (abs_le.mp hu)⟩
  have all := (Finset.range n).eventually_all.mpr (fun i hi => label i (Finset.mem_range.mp hi))
  obtain ⟨δ,hδ,valid⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (all.filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  exact ⟨δ,hδ,fun _ hτ i hi => valid hτ i (Finset.mem_range.mpr hi)⟩

/-- The parameter order in Lemma 2.1. For every permitted η and γ the
rational width K precedes a single τ₀ valid for all windows, all their real
inputs, all labels and t=0. The labeled branches are those of window_C1. -/
theorem pole_windows (n : ℕ) {s : ℕ} (hs : 0<s) (R : ℝ) (hR : 0≤R) :
    ∃ η₀ > (0:ℝ), ∀ η ∈ Ioo 0 η₀,
      (∀ j≤n, ∀ u : ℝ, |u|≤R → windowInput n j η u ∈ Ioo 0 (1/2:ℝ)) ∧
      (∀ j k, j<k → k≤n → ∀ u v : ℝ, |u|≤R → |v|≤R →
        windowInput n j η u < windowInput n k η v) ∧
      ∃ γ₀ > (0:ℝ), ∀ γ ∈ Ioo 0 γ₀, ∃ K : ℚ, 0<K ∧
        ∃ τ₀ > (0:ℝ), ∀ τ ∈ Ioo 0 τ₀, WindowRoots n s η γ τ R K := by
  obtain ⟨η₀,ηpos,windows⟩ := common_windows n R hR
  refine ⟨η₀,ηpos,?_⟩
  intro η hη
  obtain ⟨range,ordered,signs⟩ := windows η hη
  obtain ⟨γ₀,γpos,configs⟩ := uniform_configuration n hs hη.1
  refine ⟨range,ordered,γ₀,γpos,?_⟩
  intro γ hγ
  have nonreal (t : ℝ) (ht : t ∈ windowInputs n η R) (i : ℕ) (hi : i<n) :
      (limitingNode n i η t).im ≠ 0 := by
    rcases ht with rfl|windows
    · exact (zero_input_below n i hη.1).ne
    · obtain ⟨j,u,hu,rfl⟩ := mem_iUnion.mp windows
      have h := signs j (by omega) u (abs_le.mpr hu) i hi
      split at h
      · exact h.ne'
      · exact h.ne
  obtain ⟨K,positive,locate⟩ := compact_teardrop n s hη.1 γ (windowInputs_compact n η R) nonreal
  obtain ⟨τ₀,τpos,all⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((configs γ hγ).and locate)
  refine ⟨K,positive,τ₀,τpos,?_⟩
  intro τ hτ
  obtain ⟨config,places⟩ := all hτ
  have loc (j : ℕ) (hj : j≤n) (u : ℝ) (hu : |u|≤R) (i : ℕ) (hi : i<n) :
      if i+1 ∉ Allocation.marked n ∧ i≤j then movingPole n s i η γ τ (windowInput n j η u) ∈ teardropInterior K
      else (movingPole n s i η γ τ (windowInput n j η u)).im < 0 := by
    have p := places _ (windowInputs_mem hj η hu) i hi
    have ref := signs j hj u hu i hi
    by_cases a : i+1 ∉ Allocation.marked n ∧ i≤j
    · rw [ite_eq_left a] at ref ⊢
      exact p.1 ref
    · rw [ite_eq_right a] at ref ⊢
      exact p.2 ref
  refine ⟨config,?_,loc,?_⟩
  · intro z hz
    have hz' : (pencilAt n s η γ τ 0).IsRoot z := by simpa only [pencilAt,fixedPoly,ofReal_zero] using hz
    obtain ⟨S,_,lower,every⟩ := (config 0 (by constructor <;> norm_num)).outer
    rcases (every z).mp hz' with ⟨i,hi,rfl⟩ | out
    · exact (places 0 (mem_insert 0 _) i hi).2 (zero_input_below n i hη.1)
    · exact (lower z out).2.2.1
  · intro j hj u hu z
    have inside := range j hj u hu
    simpa only [and_assoc] using enclosures (active := fun i => i+1 ∉ Allocation.marked n ∧ i≤j)
      (config _ ⟨inside.1.le,inside.2.le⟩) (loc j hj u hu) z

end Waterdrop.Pencil
