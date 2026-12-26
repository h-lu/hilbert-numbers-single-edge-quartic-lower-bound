module

public import Waterdrop.Lens.CriticalNeighborhood
public import Waterdrop.Dynamics.FieldLinearization

@[expose] public section

/-! Analytic saddle coordinates for the selected physical Hamiltonian. The
coordinate product is the exact energy throughout each chart target. -/

noncomputable section
namespace Waterdrop.Lens
open Hilbert16Target PlaneCurvature MvPolynomial
open scoped ContDiff

/-- Invert the evaluated polynomial map using the matrix of its actual
formal partials. -/
theorem polynomial_chart (X : PolynomialVectorField) (v : Space)
    (det : Matrix.det (fun i j : Fin 2 => eval v (pderiv j (X i)))≠0) :
    ∃ e : OpenPartialHomeomorph Space Space, (e : Space→Space)=fieldValue X ∧ v∈e.source ∧
      ContDiffAt ℝ ω (e.symm : Space→Space) (fieldValue X v) := by
  let f := fieldValue X
  have smooth : ContDiff ℝ ω f := contDiff_pi.mpr fun i => (AnalyticOnNhd.eval_mvPolynomial (X i)).contDiff
  obtain ⟨L,same⟩ := polynomial_derivative_invertible X v det
  have diff : HasFDerivAt f (L : Space →L[ℝ] Space) v := by
    rw [same]
    exact (smooth.differentiable (by simp) v).hasFDerivAt
  have sm := smooth.contDiffAt (x := v)
  exact ⟨sm.toOpenPartialHomeomorph f diff (by simp),rfl,
    sm.mem_toOpenPartialHomeomorph_source diff (by simp),sm.to_localInverse diff (by simp)⟩

theorem saddle_chart {p : Parameters} {v : Space} (vy : v 1=0) (gap : atPoint p.Δ v=0)
    (dx : atPoint (pderiv 0 p.Δ) v≠0) :
    ∃ e : OpenPartialHomeomorph Space Space, v∈e.source ∧ e v=0 ∧
      (∀ z, e z= ![-z 1,atPoint p.Δ z]) ∧ ContDiffAt ℝ ω (e.symm : Space→Space) 0 ∧
      ∀ w∈e.target, atPoint p.H (e.symm w)=w 0*w 1 := by
  let X : PolynomialVectorField := ![-MvPolynomial.X 1,toReal p.Δ]
  have det : Matrix.det (fun i j : Fin 2 => eval v (pderiv j (X i)))≠0 := by
    rw [Matrix.det_fin_two (fun i j : Fin 2 => eval v (pderiv j (X i)))]
    simpa [X,pderiv_X,toReal,pderiv_map,atPoint] using dx
  obtain ⟨e,eq,src,smooth⟩ := polynomial_chart X v det
  have ev (z : Space) : e z= ![-z 1,atPoint p.Δ z] := by
    rw [show e z=fieldValue X z from congrFun eq z]
    funext i
    fin_cases i <;> simp [fieldValue,X,atPoint]
  have ze : e v=0 := by rw [ev,vy,gap]; ext i; fin_cases i <;> simp
  refine ⟨e,src,ze,ev,?_,?_⟩
  · rw [← eq,ze] at smooth
    exact smooth
  · intro w hw
    have back := e.right_inv hw
    rw [ev] at back
    have a := congrFun back 0
    have b := congrFun back 1
    change -(e.symm w 1)=w 0 at a
    change atPoint p.Δ (e.symm w)=w 1 at b
    rw [← a,← b]
    simp [Parameters.H,atPoint,toReal]

theorem EnergyGeometry.vertex_charts {p : Parameters} {c : Space} (geo : EnergyGeometry p c)
    (v : Space) (hv : v=leftVertex ∨ v=rightVertex) :
    ∃ e : OpenPartialHomeomorph Space Space, v∈e.source ∧ e v=0 ∧
      (∀ z, e z= ![-z 1,atPoint p.Δ z]) ∧ ContDiffAt ℝ ω (e.symm : Space→Space) 0 ∧
      ∀ w∈e.target, atPoint p.H (e.symm w)=w 0*w 1 := by
  have vy : v 1=0 := by rcases hv with rfl|rfl <;> rfl
  have mem : v∈({c,leftVertex,rightVertex} : Set Space) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    exact Or.inr hv
  rw [← geo.closed_critical] at mem
  apply saddle_chart vy ((chord_critical_iff p v vy).mp mem.2)
  rcases hv with rfl|rfl
  · exact geo.transverse_vertices.1
  · exact geo.transverse_vertices.2

end Waterdrop.Lens
