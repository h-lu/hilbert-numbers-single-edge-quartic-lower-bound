module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic

/-! Persistence and exhaustive counting of finitely many regular zeros
on a fixed compact set, including exclusion of new zeros off the local graphs. -/

@[expose] public noncomputable section
namespace Waterdrop
open Set Filter
open scoped ContDiff Topology

theorem compact_implicit_zeros {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Finite ι]
    {F : P×E→E} {t : P} {K : Set E} {v : ι→E} (compact : IsCompact K) (cont : Continuous F)
    (inside : ∀ i, v i∈interior K) (roots : ∀ z∈K, F (t,z)=0 ↔ z∈range v)
    {n : ℕ∞ω} (order : n≠0) (sm : ∀ i, ContDiffAt ℝ n F (t,v i))
    (reg : ∀ i, (fderiv ℝ F (t,v i) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible) :
    ∃ b : ι→P→E, (∀ i, b i t=v i ∧ ContDiffAt ℝ n (b i) t) ∧
      ∀ᶠ s in 𝓝 t, {z∈K | F (s,z)=0}=range (fun i => b i s) := by
  let b := fun i => (sm i).implicitFunction order (reg i)
  have start (i) : b i t=v i := (sm i).implicitFunction_apply_self order (reg i)
  have smooth (i) : ContDiffAt ℝ n (b i) t := (sm i).contDiffAt_implicitFunction order (reg i)
  have zero (i) : F (t,v i)=0 := (roots _ (interior_subset (inside i))).2 ⟨i,rfl⟩
  have solve (i) : ∀ᶠ s in 𝓝 t, b i s∈K ∧ F (s,b i s)=0 := by
    have near : ∀ᶠ s in 𝓝 t, b i s∈K := (smooth i).continuousAt.tendsto ((start i).symm ▸ mem_interior_iff_mem_nhds.mp (inside i))
    exact near.and (by simpa only [zero] using (sm i).eventually_apply_implicitFunction order (reg i))
  have exhaust : ∀ᶠ s in 𝓝 t, ∀ z∈K, F (s,z)=0 → z∈range (fun i => b i s) := by
    apply compact.eventually_forall_of_forall_eventually
    intro z hz
    by_cases fixed : F (t,z)=0
    · obtain ⟨i,rfl⟩ := (roots z hz).1 fixed
      filter_upwards [(sm i).eventually_apply_eq_iff_implicitFunction order (reg i)] with q hq h
      exact ⟨i,hq.mp (h.trans fixed.symm)⟩
    · filter_upwards [cont.continuousAt.eventually_ne fixed] with q hq h using (hq h).elim
  refine ⟨b,fun i => ⟨start i,smooth i⟩,?_⟩
  filter_upwards [eventually_all.mpr solve,exhaust] with s all only
  exact Set.Subset.antisymm (fun z hz => only z hz.1 hz.2) (by rintro _ ⟨i,rfl⟩; exact all i)

/-- All zeros on a fixed compact set enter any open neighborhood of
its reference zeros. No regularity of the reference zeros is needed. -/
theorem compact_zeros_enter_open {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] {F : P×X→Y} {t : P} {target : Y} {K U : Set X}
    (compact : IsCompact K) (op : IsOpen U) (cont : Continuous F)
    (base : ∀ z∈K, F (t,z)=target → z∈U) :
    ∀ᶠ s in 𝓝 t, ∀ z∈K, F (s,z)=target → z∈U := by
  apply compact.eventually_forall_of_forall_eventually
  intro z hz
  by_cases fixed : F (t,z)=target
  · have near : ∀ᶠ w : P×X in 𝓝 (t,z), w.2∈U := continuous_snd.continuousAt.tendsto (op.mem_nhds (base z hz fixed))
    exact near.mono fun _ mem _ => mem
  · exact (cont.continuousAt.eventually_ne fixed).mono fun _ ne eq => (ne eq).elim

end Waterdrop
