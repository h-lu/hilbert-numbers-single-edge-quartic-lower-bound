module

public import Waterdrop.Dynamics.CorrectionWitness
public import Waterdrop.Dynamics.FieldDegree

@[expose] public section

/-! The Appendix E degree calculation and all the selected first-variation
zeros belong to one corrected rational family. -/

noncomputable section
namespace Waterdrop
open Set Function Hilbert16Target PlanarDynamics PlaneCurvature Lens Lens.ChordExtension

/-- On a single positive interval both components of the corrected real field
have degree D. The same interval also excludes any common complex factor in
the closed-lens case. -/
theorem CorrectedLevels.exact_degree_interval {D : ℕ} {r : Region} {p : Parameters}
    {a b S : ChordExtension.Family} {c : Space} (data : Pencil.RawDegrees D r p a b S)
    (σ k s t : ℚ) {ι : Type*} {e : ι→ℝ} :
    let A := energyFamily p σ a b S
    let F := A.appendixFamily D p.m r k s t
    ∀ {B : SignedBrackets (orbitVariation A p c) 0 (atPoint p.H c) e}, CorrectedLevels r p c A F B →
    (∀ j, (F.perturbation j).totalDegree=if r=.closedLens ∧ D%2=0 then (A.perturbation j).totalDegree
      else max (A.perturbation j).totalDegree (A.S.totalDegree+Family.correctionOrder D p.m)) →
    ∃ δ : ℚ, 0<δ ∧ ∀ ε∈Ioo (0:ℝ) (δ:ℝ), FieldDegree (F.field ε)=D ∧
      (∀ j, (F.field ε j).totalDegree=D) ∧
      (r=.closedLens → IsRelPrime (F.complexField ε 0) (F.complexField ε 1)) := by
  intro A F B corrected powers
  obtain ⟨d,dp,h⟩ := corrected.algebraic_interval
  obtain ⟨δ,pos,small⟩ := exists_rat_btwn dp
  refine ⟨δ,by exact_mod_cast pos,?_⟩
  intro ε he
  obtain ⟨degree,prime⟩ := h ε ⟨he.1,he.2.trans small⟩
  have actual (j : Fin 2) : (F.field ε j).totalDegree=D :=
    data.corrected_field_degree σ k s t ε j (powers j) (degree j)
  exact ⟨by rw [FieldDegree,actual 0,actual 1,max_self],actual,prime⟩

/-- The exact-degree and return-bracket construction for a previously selected
boundary family. It retains any additional parameter information from that selection. -/
theorem Pencil.exact_degree_from_boundary {D : ℕ} (hD : 12≤D) (r : Region)
    {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (a b S : ChordExtension.Family) (data : Pencil.RawDegrees D r p a b S)
    (positive : ∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S)
    (pos : ∀ σ : ℚ, 0<σ → SpeedPositive (energyFamily p σ a b S) r (bottomGraph p.m p.d p.α p.θ))
    (v : Fin (Allocation.guarantee D r)→ℝ) (inj : Injective v)
    (zeros : ∀ i, v i∈Ioo 0 (1/2:ℝ) ∧ Pencil.boundaryRead p a b S (v i)=0 ∧ deriv (Pencil.boundaryRead p a b S) (v i)≠0) :
    let Φ := energyIntegral p c a b S
    ∃ l>0, ∃ T : SignedBrackets (fun u => Φ (0,u)) l (1/2:ℝ) v, ∀ cap>0,
      ∃ σ : ℚ, 0<σ ∧ (σ:ℝ)<cap ∧
        let A := energyFamily p σ a b S
        ∃ e : Fin (Allocation.guarantee D r)→ℝ, VariationLevels A p c e ∧
          ∃ B : SignedBrackets (orbitVariation A p c) 0 (atPoint p.H c) e,
            (∀ i h, h∈Icc (B.left i) (B.right i) → h/(σ:ℝ)∈Ioo (T.left i) (T.right i)) ∧
            ∀ L : ℚ, ∃ k>max 0 L, ∀ η>0, ∃ s t : ℚ, |(s:ℝ)|<η ∧ |(t:ℝ)|<η ∧
              (r=.plane → s=0 ∧ t=0) ∧ (r=.closedLens → 0<s ∧ 0<t) ∧
              let F := A.appendixFamily D p.m r k s t
              CorrectedLevels r p c A F B ∧ ∃ δ : ℚ, 0<δ ∧ ∀ ε∈Ioo (0:ℝ) (δ:ℝ),
                FieldDegree (F.field ε)=D ∧ (∀ j, (F.field ε j).totalDegree=D) ∧
                (r=.closedLens → IsRelPrime (F.complexField ε 0) (F.complexField ε 1)) := by
  have nonempty : Nonempty (Fin (Allocation.guarantee D r)) :=
    ⟨⟨0,lt_of_lt_of_le (by decide : 0<2) (Allocation.two_le_guarantee D hD r)⟩⟩
  obtain ⟨l,lp,T,lift⟩ := g.diagonal_zeros a b S positive inj zeros
  refine ⟨l,lp,T,?_⟩
  intro cap cp
  obtain ⟨σ,sp,small,_,e,ei,hits⟩ := lift cap cp
  have interiorSpeed (z : Space) (hz : z∈lensSet (bottomGraph p.m p.d p.α p.θ)) :=
    (pos σ sp).on_closure z (subset_closure hz)
  have levels := g.variation_levels (energyFamily p σ a b S) rfl interiorSpeed ei (fun i => (hits i).1)
    (fun i => g.simple_variation_of_diagonal a b S σ _ interiorSpeed (hits i).1 (hits i).2.2)
  obtain ⟨B₀⟩ := levels.brackets
  have sp' : 0<(σ:ℝ) := by exact_mod_cast sp
  have scaled (i) : e i∈Ioo (T.left i*(σ:ℝ)) (T.right i*(σ:ℝ)) :=
    ⟨(lt_div_iff₀ sp').mp (hits i).2.1.1,(div_lt_iff₀ sp').mp (hits i).2.1.2⟩
  obtain ⟨B,inside⟩ := localize_brackets B₀ (fun i => (levels.zeros i).1) scaled
  refine ⟨σ,sp,small,e,levels,B,fun i _ hh =>
    ⟨(lt_div_iff₀ sp').mpr (inside i hh).1,(div_lt_iff₀ sp').mpr (inside i hh).2⟩,?_⟩
  intro L
  obtain ⟨k,large,shift⟩ := g.appendix_correction D r _ rfl (pos σ sp) levels B L
  refine ⟨k,large,?_⟩
  intro η ηp
  obtain ⟨s,t,sh,th,plane,closed,powers,actual⟩ := shift η ηp
  exact ⟨s,t,sh,th,plane,closed,actual,CorrectedLevels.exact_degree_interval data σ k s t actual powers⟩

/-- For either positivity region the maximizing row supplies one rational
physical construction, arbitrarily small common energy scales and the
actual exact field degree on an interval after the Appendix E corrections.
The counted zeros are those of the first variation on unperturbed flights. -/
theorem Pencil.guarantee_exact_degree_witness (D : ℕ) (hD : 12≤D) (r : Region) :
    ∃ p : Parameters, 0<p.α ∧ 0<p.θ ∧ ∃ c : Space, EnergyGeometry p c ∧
      ∃ a b S : ChordExtension.Family, Pencil.RawDegrees D r p a b S ∧
      ∃ v : Fin (Allocation.guarantee D r)→ℝ, Injective v ∧
        (∀ i, v i∈Ioo 0 (1/2:ℝ) ∧ Pencil.boundaryRead p a b S (v i)=0 ∧ deriv (Pencil.boundaryRead p a b S) (v i)≠0) ∧
        (∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S) ∧
        let Φ := energyIntegral p c a b S
        ∃ l>0, ∃ T : SignedBrackets (fun u => Φ (0,u)) l (1/2:ℝ) v, ∀ cap>0,
          ∃ σ : ℚ, 0<σ ∧ (σ:ℝ)<cap ∧
            let A := energyFamily p σ a b S
            ∃ e : Fin (Allocation.guarantee D r)→ℝ, VariationLevels A p c e ∧
              ∃ B : SignedBrackets (orbitVariation A p c) 0 (atPoint p.H c) e,
                (∀ i h, h∈Icc (B.left i) (B.right i) → h/(σ:ℝ)∈Ioo (T.left i) (T.right i)) ∧
                ∀ L : ℚ, ∃ k>max 0 L, ∀ η>0, ∃ s t : ℚ, |(s:ℝ)|<η ∧ |(t:ℝ)|<η ∧
                  (r=.plane → s=0 ∧ t=0) ∧ (r=.closedLens → 0<s ∧ 0<t) ∧
                  let F := A.appendixFamily D p.m r k s t
                  CorrectedLevels r p c A F B ∧ ∃ δ : ℚ, 0<δ ∧ ∀ ε∈Ioo (0:ℝ) (δ:ℝ),
                    FieldDegree (F.field ε)=D ∧ (∀ j, (F.field ε j).totalDegree=D) ∧
                    (r=.closedLens → IsRelPrime (F.complexField ε 0) (F.complexField ε 1)) := by
  obtain ⟨p,ha,ht,⟨c,g⟩,a,b,S,data,positive,pos,v,inj,zeros⟩ :=
    Pencil.guarantee_graded_boundary_witness_with (fun p => ∃ c, EnergyGeometry p c)
      (fun _ hm d _ ha cap => energy_geometry hm d ha cap) D hD r
  exact ⟨p,ha,ht,c,g,a,b,S,data,v,inj,zeros,positive,
    exact_degree_from_boundary hD r g a b S data positive pos v inj zeros⟩

end Waterdrop
