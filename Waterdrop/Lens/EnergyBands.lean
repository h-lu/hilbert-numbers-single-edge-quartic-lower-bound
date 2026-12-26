module

public import Waterdrop.Analysis.LevelBandCharts
public import Waterdrop.Lens.SaddleChart
public import Waterdrop.Lens.PolarLevels

@[expose] public section

/-! On the actual deformed lens, the two vertex charts and a finite cover
of the regular remainder give one uniform area bound for every thin band. -/

noncomputable section
namespace Waterdrop.Lens
open Set MeasureTheory MvPolynomial Hilbert16Target PlaneCurvature
open scoped NNReal ENNReal ContDiff

/-- Real energy is the first coordinate of an analytic chart at every
regular point of the zero level. -/
theorem regular_energy_chart {P : QPoly} {v : Space} (zero : atPoint P v=0) (reg : ¬Critical P v) :
    ∃ e : OpenPartialHomeomorph Space Space, v∈e.source ∧ e v=0 ∧
      ContDiffAt ℝ ω (e.symm : Space→Space) 0 ∧ ∀ z, e z 0=atPoint P z := by
  let Xf := fun j : Fin 2 => (![toReal P,MvPolynomial.X j-C (v j)] : PolynomialVectorField)
  have choice : ∃ j, Matrix.det (fun i k : Fin 2 => eval v (pderiv k (Xf j i)))≠0 := by
    by_cases hx : atPoint (pderiv 0 P) v=0
    · have hy : atPoint (pderiv 1 P) v≠0 := fun eq => reg ⟨hx,eq⟩
      refine ⟨0,?_⟩
      rw [Matrix.det_fin_two (fun i k => eval v (pderiv k (Xf 0 i)))]
      simpa [Xf,pderiv_X,atPoint,toReal,pderiv_map] using hy
    · refine ⟨1,?_⟩
      rw [Matrix.det_fin_two (fun i k => eval v (pderiv k (Xf 1 i)))]
      simpa [Xf,pderiv_X,atPoint,toReal,pderiv_map] using hx
  obtain ⟨j,jac⟩ := choice
  obtain ⟨e,eq,src,sm⟩ := polynomial_chart (Xf j) v jac
  have first (z : Space) : e z 0=atPoint P z := by rw [eq]; rfl
  have center : e v=0 := by
    funext i
    fin_cases i
    · exact (first v).trans zero
    · rw [eq]
      simp [Xf,fieldValue]
  exact ⟨e,src,center,(show fieldValue (Xf j) v=0 by rwa [← eq]).symm ▸ sm,first⟩

/-- Local estimates use product slices at the vertices, and strips in the
actual energy coordinate at every other point of the closed zero level. -/
theorem EnergyGeometry.local_band {p : Parameters} {c : Space} (g : EnergyGeometry p c) {x : Space}
    (hx : x∈closure (lensSet (bottomGraph p.m p.d p.α p.θ))) (zero : atPoint p.H x=0) :
    ∃ (V : Set Space) (M : ℝ≥0), IsOpen V ∧ x∈V ∧
      BandCover.LocalBound volume (lensSet (bottomGraph p.m p.d p.α p.θ)) (atPoint p.H) V M := by
  by_cases vertex : x=leftVertex ∨ x=rightVertex
  · obtain ⟨e,src,center,coords,smooth,_⟩ := g.vertex_charts x vertex
    apply BandCover.product_chart e src center (smooth.of_le (by simp))
    intro z hz
    have identity : atPoint p.H z= -(z 1)*atPoint p.Δ z := by simp [Parameters.H,atPoint,toReal]
    have up := neg_pos.mpr hz.2.2
    have gap : 0<atPoint p.Δ z := pos_of_mul_pos_right (identity ▸ g.positive z hz) up.le
    rw [coords]
    exact ⟨up.le,gap.le,identity⟩
  · have regular : ¬Critical p.H x := by
      intro critical
      have mem : x∈({c,leftVertex,rightVertex}:Set Space) := g.closed_critical ▸ ⟨hx,critical⟩
      rcases mem with xc|other
      · exact (g.positive c g.center_mem).ne' (xc ▸ zero)
      · exact vertex other
    obtain ⟨e,src,center,sm,first⟩ := regular_energy_chart zero regular
    exact BandCover.regular_chart e src center (sm.of_le (by simp)) (fun z _ => (first z).symm)

/-- A uniform bound for genuine physical Lebesgue area. At a zero lower
endpoint the cost is b(1+|log b|). At a positive lower endpoint it is
(b-a)(1+|log a|). Constants depend only on the fixed lens. -/
theorem EnergyGeometry.band_volume {p : Parameters} {c : Space} (g : EnergyGeometry p c) :
    ∃ δ>0, ∃ M : ℝ≥0, ∀ a b : ℝ, 0≤a → a<b → b≤δ →
      volume (BandCover.band (lensSet (bottomGraph p.m p.d p.α p.θ)) (atPoint p.H) a b)≤
        (M:ℝ≥0∞)*ENNReal.ofReal (ProductBand.modulus a b) :=
  BandCover.finite_cover subset_closure g.compact_closure (smooth_atPoint p.H).continuous
    (fun _ hx hz => g.local_band hx hz)

end Waterdrop.Lens
