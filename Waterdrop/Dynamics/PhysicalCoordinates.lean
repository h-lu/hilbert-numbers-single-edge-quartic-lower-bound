module

public import Waterdrop.Statement
public import Waterdrop.Lens.ChordExtension

@[expose] public section

/-! Evaluation and closed-lens coordinates shared by the physical boundary
identities and the positive-energy geometry. -/

noncomputable section
namespace Waterdrop
open Set Hilbert16Target
theorem closed_lens_coordinates {g : ℝ→ℝ} (hg : ContinuousOn g (Icc (-1:ℝ) 1))
    {z : Hilbert16Target.Plane} (hz : z∈closure (lensSet g)) :
    z 0∈Icc (-1:ℝ) 1 ∧ g (z 0)≤z 1 ∧ z 1≤0 := by
  let I := (fun z : Hilbert16Target.Plane => z 0) ⁻¹' Icc (-1:ℝ) 1
  have closed : IsClosed I := isClosed_Icc.preimage (continuous_apply 0)
  have floor := closed.isClosed_le (hg.comp (continuous_apply 0).continuousOn (fun _ hx => hx))
    (continuous_apply 1).continuousOn
  have top : IsClosed {z : Hilbert16Target.Plane | z 1≤0} := isClosed_le (continuous_apply 1) continuous_const
  have h := closure_minimal (t := {q∈I | g (q 0)≤q 1} ∩ {q | q 1≤0}) (s := lensSet g)
    (fun _ h => ⟨⟨Ioo_subset_Icc_self h.1,h.2.1.le⟩,h.2.2.le⟩) (floor.inter top) hz
  exact ⟨h.1.1,h.1.2,h.2⟩


namespace Lens.ChordExtension
theorem atPoint_eq_point (P : QPoly) (z : Hilbert16Target.Plane) :
    atPoint P z=point (z 0) (z 1) P := by
  have iden : ![z 0,z 1]=z := by funext i; fin_cases i <;> rfl
  simp only [atPoint,toReal,MvPolynomial.eval_map,point,MvPolynomial.coe_eval₂Hom,iden]
  rfl


end Lens.ChordExtension
end Waterdrop
