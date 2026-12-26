module

public import Waterdrop.Dynamics.PhysicalCoordinates
public import Waterdrop.Analysis.ConvexLevels
public import Waterdrop.Analysis.PlaneCurvature

@[expose] public section

/-! The open graph lens, its closed strip, and the differential test for a
stationary point of the actual rational polynomial. -/

noncomputable section
namespace Waterdrop
open Set Hilbert16Target PlaneCurvature
open scoped Topology

def graphStrip (g : ℝ→ℝ) : Set Plane :=
  {z | z 0 ∈ Icc (-1:ℝ) 1 ∧ g (z 0)≤z 1 ∧ z 1≤0}

theorem lens_open {g : ℝ→ℝ} (hg : ∀ x ∈ Ioo (-1:ℝ) 1, ContinuousAt g x) : IsOpen (lensSet g) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hx := (continuous_apply 0).continuousAt (x := z)
  have hy := (continuous_apply 1).continuousAt (x := z)
  exact Filter.Eventually.and (hx (Ioo_mem_nhds hz.1.1 hz.1.2))
    ((((hg _ hz.1).comp (f := fun w : Plane => w 0) hx).eventually_lt hy hz.2.1).and (hy.eventually_lt continuousAt_const hz.2.2))

theorem lens_convex {g : ℝ→ℝ} (cg : ConvexOn ℝ (Icc (-1:ℝ) 1) g) : Convex ℝ (lensSet g) := by
  intro z hz w hw a b ha hb hab
  have coord := convex_Ioo (-1:ℝ) 1 hz.1 hw.1 ha hb hab
  have y := convex_Iio (0:ℝ) hz.2.2 hw.2.2 ha hb hab
  refine ⟨coord,lt_of_le_of_lt (cg.2 (Ioo_subset_Icc_self hz.1) (Ioo_subset_Icc_self hw.1) ha hb hab) ?_,y⟩
  change a*g (z 0)+b*g (w 0)<a*z 1+b*w 1
  rcases ha.eq_or_lt with rfl|ap
  · have hb1 : b=1 := by simpa using hab
    simpa [hb1] using hw.2.1
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz.2.1 ap) (mul_le_mul_of_nonneg_left hw.2.1.le hb)

theorem lens_nonempty {g : ℝ→ℝ} (hg : g 0<0) : (lensSet g).Nonempty :=
  ⟨![0,g 0/2],by change (0:ℝ)∈Ioo (-1) 1 ∧ g 0<g 0/2 ∧ g 0/2<0; exact ⟨by norm_num,by linarith,by linarith⟩⟩

theorem lens_closure {g : ℝ→ℝ} (cont : ContinuousOn g (Icc (-1:ℝ) 1))
    (cv : ConvexOn ℝ (Icc (-1:ℝ) 1) g) (ne : (lensSet g).Nonempty) :
    closure (lensSet g)=graphStrip g := by
  refine Subset.antisymm (fun _ hz => closed_lens_coordinates cont hz) ?_
  obtain ⟨w,hw⟩ := ne
  intro z hz
  have seg : openSegment ℝ z w ⊆ lensSet g := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    have zl := hz.1.1
    have zr := hz.1.2
    have wl := hw.1.1
    have wr := hw.1.2
    have left : -1<a*z 0+b*w 0 := by
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr zl),mul_pos hb (sub_pos.mpr wl)]
    have right : a*z 0+b*w 0<1 := by
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr zr),mul_pos hb (sub_pos.mpr wr)]
    exact ⟨⟨left,right⟩,(cv.2 hz.1 (Ioo_subset_Icc_self hw.1) ha.le hb.le hab).trans_lt
      (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hz.2.1 ha.le) (mul_lt_mul_of_pos_left hw.2.1 hb)),
      add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha.le hz.2.2)
        (mul_neg_of_pos_of_neg hb hw.2.2)⟩
  exact closure_mono seg (segment_subset_closure_openSegment (left_mem_segment ..))

/-- Critical means vanishing of both evaluated formal partial derivatives. -/
def Critical (P : QPoly) (z : Plane) : Prop :=
  atPoint (MvPolynomial.pderiv 0 P) z=0 ∧ atPoint (MvPolynomial.pderiv 1 P) z=0

theorem atPoint_ray (P : QPoly) (z v : Plane) (t : ℝ) :
    HasDerivAt (fun u => atPoint P (ray z v u))
      (atPoint (MvPolynomial.pderiv 0 P) (ray z v t)*v 0+
       atPoint (MvPolynomial.pderiv 1 P) (ray z v t)*v 1) t := by
  simpa only [atPoint,toReal,slopeAt,MvPolynomial.pderiv_map] using read_derivative (toReal P) z v t

theorem critical_of_localMax {P : QPoly} {z : Plane} (h : IsLocalMax (atPoint P) z) : Critical P z := by
  have d := h.hasFDerivAt_eq_zero (Hilbert16.evalPDeriv (toReal P) z).1
  have eq (i : Fin 2) := congrArg (fun L : Plane →L[ℝ] ℝ => L (Pi.single i 1)) d
  constructor
  · simpa [atPoint,toReal,Fin.sum_univ_two,MvPolynomial.pderiv_map] using eq 0
  · simpa [atPoint,toReal,Fin.sum_univ_two,MvPolynomial.pderiv_map] using eq 1

theorem critical_strict_max {P : QPoly} {K : Set Plane} {z : Plane} {k : ℝ}
    (hk : 0<k) (hz : z∈K) (below : ∀ w∈K, w 1<0)
    (conc : StrictConcaveOn ℝ K (fun w => weight k w*(atPoint P w-atPoint P z)))
    (crit : Critical P z) : ∀ w∈K, w≠z → atPoint P w<atPoint P z := by
  apply ConvexLevels.strict_max_of_stationary hz (fun w hw => weight_pos hk (below w hw)) conc
  intro v
  have dh := atPoint_ray P z v 0
  rw [ray_zero,crit.1,crit.2] at dh
  have inv := (coord_derivative z v 1 0).neg.inv (by change -(ray z v 0 1)≠0; rw [ray_zero]; exact neg_ne_zero.mpr (below z hz).ne)
  have result := (inv.add_const k).mul (dh.sub_const (atPoint P z))
  convert result using 1
  · rfl
  · simp [ray_zero]

/-- Moving from a regular level point toward any point of higher energy
has positive first derivative when the weighted level difference is concave. -/
theorem inward_derivative_pos {P : QPoly} {K : Set Plane} {z c : Plane} {k : ℝ}
    (hk : 0<k) (hz : z∈K) (hc : c∈K) (below : ∀ w∈K, w 1<0)
    (higher : atPoint P z<atPoint P c)
    (conc : StrictConcaveOn ℝ K (fun w => weight k w*(atPoint P w-atPoint P z))) :
    0<atPoint (MvPolynomial.pderiv 0 P) z*(c 0-z 0)+atPoint (MvPolynomial.pderiv 1 P) z*(c 1-z 1) := by
  let v := c-z
  have ne : c≠z := fun eq => higher.ne (congrArg (atPoint P) eq.symm)
  have sc := strictConcave_ray conc hz hc ne
  have dh := atPoint_ray P z v 0
  have inv := (coord_derivative z v 1 0).neg.inv
    (by change -(ray z v 0 1)≠0; rw [ray_zero]; exact neg_ne_zero.mpr (below z hz).ne)
  have d := (inv.add_const k).mul (dh.sub_const (atPoint P z))
  have q := sc.slope_lt_of_hasDerivAt (by norm_num : (0:ℝ)∈Icc 0 1)
    (by norm_num : (1:ℝ)∈Icc 0 1) zero_lt_one d
  simp only [slope_def_field,ray_zero,ray_end,sub_zero,div_one,sub_self,mul_zero,
    Pi.inv_apply,Pi.neg_apply,zero_add] at q
  have pos := mul_pos (weight_pos hk (below c hc)) (sub_pos.mpr higher)
  exact pos_of_mul_pos_right (pos.trans q) (weight_pos hk (below z hz)).le

theorem drift_zero_iff {A : Family} {z : Plane} (hs : atPoint A.S z≠0) :
    fieldValue (A.field 0) z=0 ↔ Critical A.H z := by
  constructor
  · intro h
    have u := congrFun h 0
    have v := congrFun h 1
    simp [fieldValue,Family.field,Family.drift] at u v
    exact ⟨v.resolve_left hs,u.resolve_left hs⟩
  · rintro ⟨hx,hy⟩
    funext i
    fin_cases i <;> simp_all [fieldValue,Family.field,Family.drift,atPoint]

end Waterdrop
