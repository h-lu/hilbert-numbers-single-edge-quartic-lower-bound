module

public import Waterdrop.Analysis.CompactBranch
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Uniform first-variation limits of an actual difference quotient on a
compact input set, including the ordinary input derivative at its endpoints. -/

@[expose] public noncomputable section
namespace Waterdrop
open Set Filter
open scoped Topology

theorem uniform_normalized_displacement {P : ℝ→ℝ→ℝ} {G : ℝ×ℝ→ℝ} {M : ℝ→ℝ}
    {K J : Set ℝ} (compact : IsCompact K) (inside : K⊆J) (op : IsOpen J)
    {d : ℝ} (dp : 0<d) (smooth : ∀ h∈K, ContDiffAt ℝ 1 G (0,h))
    (displacement : ∀ ε∈Ioo 0 d, ∀ h∈J, P ε h=h+ε*G (ε,h))
    (base : EqOn (fun h => G (0,h)) M J) :
    TendstoUniformlyOn (fun ε h => (P ε h-h)/ε) M (𝓝[>] (0:ℝ)) K ∧
    TendstoUniformlyOn (fun ε => deriv (fun h => (P ε h-h)/ε)) (deriv M) (𝓝[>] (0:ℝ)) K := by
  have read {ε : ℝ} (he : ε∈Ioo 0 d) : EqOn (fun h => G (ε,h)) (fun h => (P ε h-h)/ε) J := by
    intro h hh
    change G (ε,h)=(P ε h-h)/ε
    rw [displacement ε he h hh]
    field_simp [he.1.ne']
    ring
  have tend {F : ℝ→ℝ→ℝ} {f : ℝ→ℝ} (h : TendstoUniformlyOn F f (𝓝 0) K) :
      TendstoUniformlyOn F f (𝓝[>] 0) K :=
    tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.mpr (h.tendstoUniformlyOnFilter.mono_left nhdsWithin_le_nhds)
  have pos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε := self_mem_nhdsWithin
  have small : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε∈Ioo 0 d :=
    pos.and ((gt_mem_nhds dp).filter_mono nhdsWithin_le_nhds)
  have val := tend (CompactBranch.uniform_slice compact fun h hh => (smooth h hh).continuousAt)
  have slope := tend (CompactBranch.uniform_input_deriv compact smooth)
  exact ⟨(val.congr_right (base.mono inside)).congr (small.mono fun _ he => (read he).mono inside),
    (slope.congr_right (fun _ hh => (base.eventuallyEq_of_mem (op.mem_nhds (inside hh))).deriv_eq)).congr
      (small.mono fun _ he _ hh => ((read he).eventuallyEq_of_mem (op.mem_nhds (inside hh))).deriv_eq)⟩

end Waterdrop
