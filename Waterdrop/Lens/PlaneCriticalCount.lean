module

public import Waterdrop.Lens.PlaneStationary
public import Waterdrop.Dynamics.GeometricWitness

@[expose] public section

/-! Global exhaustion of the critical points for small positive rational
deformations, with the center of the same physical period lens. -/

noncomputable section
namespace Waterdrop.Lens
open Set Filter Polynomial Hilbert16Target PlaneCurvature
open scoped Topology Polynomial

private theorem chord_roots_on {m : ℕ} (hm : 2 ≤ m) (ev : Even m) (d : ℕ) {α : ℚ} (ha : 0<α)
    {B : Set ℝ} (compact : IsCompact B) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x∈B,
      (chordBase m α).eval x+t*(chordChange m d α).eval x=0 ↔ x= -1 ∨ x=1 := by
  obtain ⟨h,inside,_,crit,roots⟩ := chord_reference hm ev ha
  have fixed (x : ℚ) (e : x= -1 ∨ x=1) : (chordChange m d α).eval (x:ℝ)=0 := by
    simp [chordChange,line_end ha.ne' _ e,pow_mul]
  have keep := FixedRoots.compact_affine (f:=chordBase m α) (g:=chordChange m d α) compact
    (fun x _ eq => by
      rcases (roots x).mp eq with l|r
      · subst x
        exact ⟨fun z => inside.1.ne ((crit _).mp z),by simpa using fixed (-1) (.inl rfl)⟩
      · subst x
        exact ⟨fun z => inside.2.ne' ((crit _).mp z),by simpa using fixed 1 (.inr rfl)⟩)
  exact keep.mono fun t ht x hx => (ht x hx).trans (roots x)

private theorem offChord_enters_lens {m : ℕ} (hm : 2 ≤ m) (ev : Even m) (d : ℕ) {α : ℚ} (ha : 0<α)
    {K : Set Space} (compact : IsCompact K) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ w∈K, offChord m d α t w=0 → w∈lensSet (bottomGraph m d α t) := by
  apply compact.eventually_forall_of_forall_eventually
  intro z _
  by_cases base : offChord m d α 0 z=0
  · obtain ⟨inside,above,below⟩ := offChord_zero_mem hm ev d ha base
    let X := fun u : ℝ×Space => u.2 0
    let Y := fun u : ℝ×Space => u.2 1
    have cx : Continuous X := (continuous_apply _).comp continuous_snd
    have cy : Continuous Y := (continuous_apply _).comp continuous_snd
    have graph : ContinuousAt (Function.uncurry (bottomGraph m d α) ∘ (fun u : ℝ×Space => (u.1,u.2 0))) (0,z) := by
      apply ContinuousAt.comp
      · exact (bottomGraph_analyticAt m d α (z 0)).continuousAt
      · exact (continuous_fst.prodMk cx).continuousAt
    have a := (cx.tendsto (0,z)).eventually (isOpen_Ioo.mem_nhds inside)
    have b := (cy.tendsto (0,z)).eventually (gt_mem_nhds below)
    have mid := graph.eventually_lt cy.continuousAt above
    filter_upwards [a,mid,b] with u ax by' cy' using fun _ => ⟨ax,by',cy'⟩
  · have near : ∀ᶠ u : ℝ×Space in 𝓝 (0,z), offChord m d α u.1 u.2≠0 :=
      (continuous_offChord m d α).continuousAt (x:=(0,z)) |>.eventually_ne base
    filter_upwards [near] with u h using fun eq => (h eq).elim

theorem plane_global_critical {m : ℕ} (hm : 2 ≤ m) (ev : Even m) {α : ℚ} (ha : 0<α) :
    ∃ T>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<T → ∀ c, EnergyGeometry ⟨m,m-1,α,θ⟩ c →
      {z | Critical (Parameters.mk m (m-1) α θ).H z}={c,leftVertex,rightVertex} := by
  obtain ⟨K,compact,bound⟩ := plane_critical_compact m hm ev ha
  have chord := chord_roots_on hm ev (m-1) ha (compact.image (continuous_apply (0:Fin 2)))
  have internal := offChord_enters_lens hm ev (m-1) ha compact
  obtain ⟨T,pos,keep⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    ((chord.and internal).filter_mono nhdsWithin_le_nhds)
  refine ⟨min T 1,lt_min pos zero_lt_one,?_⟩
  intro θ hp small c geo
  let p := Parameters.mk m (m-1) α θ
  have tr : (0:ℝ)<θ := by exact_mod_cast hp
  obtain ⟨on,off⟩ := keep ⟨tr,small.trans_le (min_le_left ..)⟩
  have unit : θ∈Icc (0:ℚ) 1 := ⟨hp.le,by exact_mod_cast (small.trans_le (min_le_right ..)).le⟩
  refine Subset.antisymm (fun z crit => ?_) ?_
  · have hz := bound θ unit z crit
    rcases (p.stationary_coordinates ha hm).mp crit with ⟨ch,zero⟩|zero
    · rcases (on (z 0) (mem_image_of_mem _ hz)).mp zero with l|r
      · exact Or.inr (Or.inl (by funext i; fin_cases i; exact l; exact ch))
      · exact Or.inr (Or.inr (by funext i; fin_cases i; exact r; exact ch))
    · rw [← geo.closed_critical]
      exact ⟨subset_closure (off z hz zero),crit⟩
  · intro z mem
    rw [← geo.closed_critical] at mem
    exact mem.2

theorem plane_drift_three {m : ℕ} (hm : 2 ≤ m) (ev : Even m) {α : ℚ} (ha : 0<α) (cap : α<1) :
    ∃ T>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<T → ∃ c, EnergyGeometry ⟨m,m-1,α,θ⟩ c ∧
      ∀ A : Family, A.H=(Parameters.mk m (m-1) α θ).H → (∀ w, 0<atPoint A.S w) →
        equilibria (A.field 0)={c,leftVertex,rightVertex} := by
  obtain ⟨T,tp,classify⟩ := plane_global_critical hm ev ha
  obtain ⟨G,gp,geom⟩ := energy_geometry hm (m-1) ha cap
  refine ⟨min T G,lt_min tp gp,?_⟩
  intro θ hp small
  obtain ⟨c,g⟩ := geom θ hp (small.trans_le (min_le_right ..))
  refine ⟨c,g,?_⟩
  intro A energy positive
  rw [← classify θ hp (small.trans_le (min_le_left ..)) c g]
  ext z
  change fieldValue (A.field 0) z=0 ↔ Critical _ z
  rw [← energy]
  exact drift_zero_iff (positive z).ne'

end Waterdrop.Lens
