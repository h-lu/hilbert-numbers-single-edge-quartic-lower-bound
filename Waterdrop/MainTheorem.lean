module

public import Waterdrop.Dynamics.PlaneRealization
public import Waterdrop.Allocation.QuarticGrowth

@[expose] public section

/-! Theorem 1.1 of the published standalone waterdrop manuscript. -/

namespace Waterdrop

theorem main_theorem : MainStatement := by
  refine ⟨?_,uniform_quartic_growth⟩
  intro D degree region
  cases region
  · exact plane_realization D degree
  · exact closedLens_realization D degree

end Waterdrop
