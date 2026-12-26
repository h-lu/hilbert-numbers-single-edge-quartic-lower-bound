module

public import Waterdrop.Dynamics.CorrectedLevels
public import Waterdrop.Analysis.LocalBrackets

@[expose] public section

/-! Appendix E corrections to the counted positive-energy witness, with
the common rational deformation and energy scale of the Stokes construction. -/

noncomputable section
namespace Waterdrop
open Set Function PlanarDynamics PlaneCurvature Lens Lens.ChordExtension

/-- For every requested degree and region, select the matching boundary
and positive-energy brackets once. For arbitrarily large thresholds on the
power coefficient and arbitrarily small bounds on the rational shifts,
the actual corrected family realizes all the conclusions of CorrectedLevels. -/
theorem Pencil.guarantee_correction_witness (D : ℕ) (hD : 12≤D) (r : Region) :
    ∃ p : Lens.Parameters, 0<p.α ∧ 0<p.θ ∧ ∃ c : Space, ∃ _g : EnergyGeometry p c,
      ∃ a b S : ChordExtension.Family, ∃ v : Fin (Allocation.guarantee D r)→ℝ, Injective v ∧
        (∀ i, v i∈Ioo 0 (1/2:ℝ) ∧ Pencil.boundaryRead p a b S (v i)=0 ∧ deriv (Pencil.boundaryRead p a b S) (v i)≠0) ∧
        (∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S) ∧
        let Φ := energyIntegral p c a b S
        ∃ l>0, ∃ T : SignedBrackets (fun u => Φ (0,u)) l (1/2:ℝ) v, ∀ cap>0,
          ∃ σ : ℚ, 0<σ ∧ (σ:ℝ)<cap ∧
            let A := energyFamily p σ a b S
            ∃ e : Fin (Allocation.guarantee D r)→ℝ, (∀ i, e i/(σ:ℝ)∈Ioo (T.left i) (T.right i)) ∧
              VariationLevels A p c e ∧ ∃ B : SignedBrackets (orbitVariation A p c) 0 (atPoint p.H c) e,
                (∀ i h, h∈Icc (B.left i) (B.right i) → h/(σ:ℝ)∈Ioo (T.left i) (T.right i)) ∧
                ∀ L : ℚ, ∃ k>max 0 L, ∀ η>0, ∃ s t : ℚ, |(s:ℝ)|<η ∧ |(t:ℝ)|<η ∧
                  (r=.plane → s=0 ∧ t=0) ∧ (r=.closedLens → 0<s ∧ 0<t) ∧
                  let F := A.appendixFamily D p.m r k s t
                  (∀ j, (F.perturbation j).totalDegree=if r=.closedLens ∧ D%2=0 then (A.perturbation j).totalDegree
                    else max (A.perturbation j).totalDegree (A.S.totalDegree+Family.correctionOrder D p.m)) ∧
                  CorrectedLevels r p c A F B := by
  obtain ⟨p,ha,ht,c,g,a,b,S,v,inj,zeros,independent,l,lp,T,chooseScale⟩ := Pencil.guarantee_variation_witness D hD r
  have nonempty : Nonempty (Fin (Allocation.guarantee D r)) :=
    ⟨⟨0,lt_of_lt_of_le (by decide : 0<2) (Allocation.two_le_guarantee D hD r)⟩⟩
  refine ⟨p,ha,ht,c,g,a,b,S,v,inj,zeros,independent,l,lp,T,?_⟩
  intro cap cp
  obtain ⟨σ,sp,small,_,speed,_,_,_,_,_,e,locations,levels⟩ := chooseScale cap cp
  obtain ⟨B₀⟩ := levels.brackets
  have pos : 0<(σ:ℝ) := by exact_mod_cast sp
  have scaled (i) : e i∈Ioo (T.left i*(σ:ℝ)) (T.right i*(σ:ℝ)) :=
    ⟨(lt_div_iff₀ pos).mp (locations i).1,(div_lt_iff₀ pos).mp (locations i).2⟩
  obtain ⟨B,inside⟩ := localize_brackets B₀ (fun i => (levels.zeros i).1) scaled
  exact ⟨σ,sp,small,e,locations,levels,B,fun i _ hh =>
    ⟨(lt_div_iff₀ pos).mpr (inside i hh).1,(div_lt_iff₀ pos).mpr (inside i hh).2⟩,
    g.appendix_correction D r _ rfl speed levels B⟩

end Waterdrop
