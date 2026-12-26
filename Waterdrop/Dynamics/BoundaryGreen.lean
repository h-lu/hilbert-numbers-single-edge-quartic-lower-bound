module

public import Waterdrop.Dynamics.StokesForm

@[expose] public section

/-! The counterclockwise bottom-minus-chord reading of the selected rational
one-form equals its curl integral over the whole physical lens. -/

noncomputable section
namespace Waterdrop.Lens.ChordExtension
open Set MeasureTheory PlaneCurvature RuledGreen PolarBoundary RealAxis
open scoped ContDiff

theorem boundary_green {p : Parameters} {c : Space} (g : EnergyGeometry p c)
    (a b S : ChordExtension.Family) {r : Region}
    (positive : ∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S) (u : ℝ) :
    Pencil.boundaryRead p a b S u = ∫ z in lensSet (bottomGraph p.m p.d p.α p.θ), curlDensity a b S (z,u) := by
  let floor := bottomGraph p.m p.d p.α p.θ
  let C := fun x : ℝ => (x,(0:ℝ))
  let V := fun x : ℝ => ((0:ℝ),floor x)
  let w := cartesianForm a b S u
  have base (x : ℝ) : HasDerivAt C ex x := (hasDerivAt_id x).prodMk (hasDerivAt_const x 0)
  have wall {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) : HasDerivAt V (0,deriv floor x) x :=
    (hasDerivAt_const x 0).prodMk ((g.analytic_bottom x hx).differentiableAt (by simp)).hasDerivAt
  have posn (q : XY) : fill C V q=(q.2,q.1*floor q.2) := by simp [fill,C,V]
  have tan (q : XY) (hq : q.2∈Icc (-1:ℝ) 1) : tangent C V q=(1,q.1*deriv floor q.2) := by
    simp [tangent,(base _).deriv,(wall hq).deriv]
  have floor_nonpos {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) : floor x≤0 := by
    rcases hx.1.eq_or_lt with h|l
    · rw [← h]; exact g.endpoints.1.le
    rcases hx.2.eq_or_lt with h|r
    · rw [h]; exact g.endpoints.2.le
    exact (g.negative x ⟨l,r⟩).le
  have membership {q : XY} (hq : q∈inner (-1) 1) :
      (fill C V q)∈coord.symm ⁻¹' lensSet floor := by
    rw [posn]
    change q.2∈Ioo (-1:ℝ) 1 ∧ floor q.2<q.1*floor q.2 ∧ q.1*floor q.2<0
    exact ⟨hq.2,by nlinarith [mul_pos (sub_pos.mpr hq.1.2) (neg_pos.mpr (g.negative _ hq.2))],
      mul_neg_of_pos_of_neg hq.1.1 (g.negative _ hq.2)⟩
  have image : fill C V '' inner (-1) 1=coord.symm ⁻¹' lensSet floor := by
    refine Subset.antisymm (fun _ h => ?_) ?_
    · obtain ⟨q,hq,rfl⟩ := h
      exact membership hq
    intro z hz
    change z.1∈Ioo (-1:ℝ) 1 ∧ floor z.1<z.2 ∧ z.2<0 at hz
    have neg := g.negative _ hz.1
    refine ⟨(z.2/floor z.1,z.1),⟨⟨div_pos_of_neg_of_neg hz.2.2 neg,(div_lt_one_of_neg neg).2 hz.2.1⟩,hz.1⟩,?_⟩
    rw [posn]
    change (z.1,z.2/floor z.1*floor z.1)=z
    rw [div_mul_cancel₀ _ neg.ne]
  have one := integral_curl w C V (a := -1) (b := 1) (by norm_num)
    (fun _ _ => contDiffAt_id.prodMk contDiffAt_const) (fun _ hx => contDiffAt_const.prodMk (g.analytic_bottom _ hx))
    (fun q hq => by
      rw [posn]
      apply smooth_cartesian
      exact (positive _ _ _ (fun _ => ⟨hq.2,
        by nlinarith [mul_nonneg (sub_nonneg.mpr hq.1.2) (neg_nonneg.mpr (floor_nonpos hq.2))],
        mul_nonpos_of_nonneg_of_nonpos hq.1.1 (floor_nonpos hq.2)⟩)).ne')
    (fun q hq => by rw [tan q (Ioo_subset_Icc_self hq.2)]; simpa [det2,V] using (g.negative _ hq.2).le)
    (fun q hq z _ eq => by
      rw [posn,posn] at eq
      have x : q.2=z.2 := congrArg Prod.fst eq
      have y : q.1*floor q.2=z.1*floor z.2 := congrArg Prod.snd eq
      rw [← x] at y
      exact Prod.ext (mul_right_cancel₀ (g.negative _ hq.2).ne y) x)
    (fun s _ => by simp [side,Form.read,V,show floor (-1)=0 from g.endpoints.1,show floor 1=0 from g.endpoints.2])
  rw [image,area_coordinates] at one
  have fg : (∫ t in (-1:ℝ)..1, edge w C V (1,t))=graphIntegral floor a b S u := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at ht
    change w.read (fill C V (1,t)) (tangent C V (1,t))=_
    rw [posn,tan _ ht]
    simp only [w,cartesianForm,Form.read,coefficient,one_mul,mul_one]
    ring
  have ch : (∫ t in (-1:ℝ)..1, edge w C V (0,t))=edgeIntegral (a.map onChord) (S.map onChord) u := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at ht
    change w.read (fill C V (0,t)) (tangent C V (0,t))=evalRat _ t u/evalRat _ t u
    rw [posn,tan _ ht,eval_onChord,eval_onChord]
    simp [w,cartesianForm,Form.read,coefficient]
  exact (one.trans (congrArg₂ (·-·) fg ch)).symm

end Waterdrop.Lens.ChordExtension
