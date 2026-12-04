module

public import Waterdrop.Analysis.RationalEdge
public import Waterdrop.Analysis.CompactBranch

/-! Stability of a parameter-dependent edge integral in the value and first
input derivative, on an arbitrary compact set of inputs. -/

@[expose] public noncomputable section
namespace Waterdrop.EdgeStability
open Set Filter MeasureTheory
open scoped Topology Polynomial

abbrev Jet := ℝ×ℝ

def jet (f : ℝ×ℝ → ℝ) (q : ℝ×ℝ) : Jet := (f q,deriv (fun t => f (q.1,t)) q.2)

def quotient (v : Jet×Jet) : Jet :=
  (v.1.1/v.2.1,(v.1.2*v.2.1-v.1.1*v.2.2)/v.2.1^2)

private theorem quotient_jet {A S : ℝ×ℝ→ℝ} {x t : ℝ}
    (a : DifferentiableAt ℝ (fun u => A (x,u)) t) (s : DifferentiableAt ℝ (fun u => S (x,u)) t)
    (nz : S (x,t)≠0) :
    quotient (jet A (x,t),jet S (x,t))=jet (fun q => A q/S q) (x,t) := by
  simp only [jet,quotient,deriv_fun_div a s nz]

/-- A single tolerance for all four scalar entries of numerator and speed
jets. Compactness supplies a neighborhood on which division is continuous. -/
theorem quotient_tolerance {K : Set (ℝ×ℝ)} (compact : IsCompact K) (ref : ℝ×ℝ→Jet×Jet)
    (cont : ∀ q ∈ K, ContinuousAt ref q) (pos : ∀ q ∈ K, 0<(ref q).2.1)
    {ε : ℝ} (hp : 0<ε) :
    ∃ δ > (0:ℝ), ∀ q ∈ K, ∀ p : Jet×Jet, dist p (ref q)<δ →
      dist (quotient p) (quotient (ref q))<ε := by
  let f := fun z : (Jet×Jet)×(ℝ×ℝ) => quotient (z.1+ref z.2)
  have h (q : ℝ×ℝ) (hq : q∈K) : ContinuousAt f (0,q) := by
    have add : ContinuousAt (fun z : (Jet×Jet)×(ℝ×ℝ) => z.1+ref z.2) (0,q) :=
      continuousAt_fst.add ((cont q hq).comp continuousAt_snd)
    have v : ContinuousAt quotient (ref q) := by
      unfold quotient
      fun_prop (disch := first | exact (pos q hq).ne' | exact pow_ne_zero 2 (pos q hq).ne')
    exact (show ContinuousAt quotient (((0,q) : (Jet×Jet)×(ℝ×ℝ)).1+ref (0,q).2) by simpa using v).comp
      (f := fun z : (Jet×Jet)×(ℝ×ℝ) => z.1+ref z.2) add
  have ev := Metric.tendstoUniformlyOn_iff.mp (CompactBranch.uniform_slice (f := f) compact h) ε hp
  obtain ⟨δ,dp,near⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨δ,dp,?_⟩
  intro q hq p close
  have diff : dist (p-ref q) 0<δ := by simpa only [dist_zero_right,← dist_eq_norm] using close
  have hit := near diff q hq
  change dist (quotient (0+ref q)) (quotient (p-ref q+ref q))<ε at hit
  simpa only [zero_add,sub_add_cancel,dist_comm (quotient (ref q))] using hit

/-- A pointwise bound on integrand jets gives twice the same bound on
their integrals on [-1,1]. The derivative is the ordinary input derivative
even when the input set used to obtain the bound has endpoints. -/
theorem integral_difference {F G : ℝ×ℝ→ℝ} {t ε : ℝ}
    (smooth : ∀ x ∈ Icc (-1:ℝ) 1, ContDiffAt ℝ 1 F (x,t) ∧ ContDiffAt ℝ 1 G (x,t))
    (bound : ∀ x ∈ Icc (-1:ℝ) 1, dist (jet F (x,t)) (jet G (x,t))≤ε) :
    let f := fun u => (∫ x in (-1:ℝ)..1, F (x,u))-(∫ x in (-1:ℝ)..1, G (x,u))
    DifferentiableAt ℝ f t ∧ max |f t| |deriv f t|≤2*ε := by
  intro f
  let I := Icc (-1:ℝ) 1
  have lr : (-1:ℝ)≤1 := by norm_num
  let O := interior {p : ℝ×ℝ | ContDiffAt ℝ 1 F p ∧ ContDiffAt ℝ 1 G p}
  have tube : I ×ˢ {t} ⊆ O := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    obtain rfl : u=t := hu
    obtain ⟨a,b⟩ := smooth x hx
    exact mem_interior_iff_mem_nhds.mpr ((a.eventually (by simp)).and (b.eventually (by simp)))
  obtain ⟨V,U,_,op,inc,hit,sub⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior tube
  have hU := op.mem_nhds (hit (mem_singleton t))
  have onI {x u : ℝ} (hx : x∈I) (hu : u∈U) : ContDiffAt ℝ 1 F (x,u) ∧ ContDiffAt ℝ 1 G (x,u) :=
    interior_subset (sub ⟨inc hx,hu⟩)
  let H := fun u x : ℝ => F (x,u)-G (x,u)
  let h := fun u => ∫ x in (-1:ℝ)..1, H u x
  have regular : ContDiffOn ℝ 1 (Function.uncurry H) (U ×ˢ uIcc (-1:ℝ) 1) := by
    rintro ⟨u,x⟩ ⟨hu,hx⟩
    obtain ⟨a,b⟩ := onI (uIcc_of_le lr ▸ hx) hu
    exact ((a.sub b).comp (u,x) (f := Prod.swap) (contDiff_snd.prodMk contDiff_fst).contDiffAt).contDiffWithinAt
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) hU regular
  have germ : f =ᶠ[𝓝 t] h := by
    filter_upwards [hU] with u hu
    apply (intervalIntegral.integral_sub _ _).symm
    · apply ContinuousOn.intervalIntegrable_of_Icc lr
      exact fun x hx => ((onI hx hu).1.continuousAt.comp (f := fun z => (z,u))
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    · apply ContinuousOn.intervalIntegrable_of_Icc lr
      exact fun x hx => ((onI hx hu).2.continuousAt.comp (f := fun z => (z,u))
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hD := hd.congr_of_eventuallyEq germ
  refine ⟨hD.differentiableAt,max_le ?_ ?_⟩
  · rw [germ.self_of_nhds]
    have v := intervalIntegral.norm_integral_le_of_norm_le_const (f := H t) (a := (-1:ℝ)) (b := 1)
      (fun x hx => by
        have h := (le_max_left _ _).trans (bound x (by simpa [uIoc_of_le lr] using Ioc_subset_Icc_self hx))
        exact (show ‖H t x‖≤ε from by simpa only [jet,Prod.dist_eq,Real.dist_eq,Real.norm_eq_abs,H] using h))
    norm_num [h,mul_comm] at v ⊢
    exact v
  · rw [← Real.norm_eq_abs,norm_deriv_eq_norm_fderiv,hD.fderiv]
    have v := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x => fderiv ℝ (fun u => H u x) t)
      (a := (-1:ℝ)) (b := 1) (fun x hx => by
        have mem : x∈I := ⟨(uIoc_of_le lr ▸ hx).1.le,(uIoc_of_le lr ▸ hx).2⟩
        obtain ⟨a,b⟩ := smooth x mem
        have da := (a.comp t (f := fun u => (x,u)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
        have db := (b.comp t (f := fun u => (x,u)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
        dsimp only [Function.comp_def] at da db
        rw [← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs,show (fun u => H u x)=(fun u => F (x,u)-G (x,u)) from rfl,deriv_fun_sub da db]
        exact (le_max_right _ _).trans (bound x mem))
    norm_num [mul_comm] at v ⊢
    exact v

/-- Compact C¹ stability for quotient integrals. The tolerance depends only
on the unperturbed numerator, speed, compact input set and requested error. -/
theorem ratio_integral_tolerance (V S : ℚ[X][X]) {T : Set ℝ} (compact : IsCompact T)
    (positive : ∃ e > (0:ℝ), ∀ x ∈ Icc (-1:ℝ) 1, ∀ t ∈ T, e≤RealAxis.evalRat S x t) {ε : ℝ} (hp : 0<ε) :
    ∃ δ > (0:ℝ), ∀ A B : ℝ×ℝ→ℝ,
      (∀ x ∈ Icc (-1:ℝ) 1, ∀ t ∈ T, ContDiffAt ℝ 1 A (x,t) ∧ ContDiffAt ℝ 1 B (x,t) ∧ 0<B (x,t)) →
      (∀ x ∈ Icc (-1:ℝ) 1, ∀ t ∈ T,
        dist (jet A (x,t)) (jet (fun q => RealAxis.evalRat V q.1 q.2) (x,t)) < δ ∧
        dist (jet B (x,t)) (jet (fun q => RealAxis.evalRat S q.1 q.2) (x,t)) < δ) →
      ∀ t ∈ T, let f := fun u => (∫ x in (-1:ℝ)..1, A (x,u)/B (x,u))-RealAxis.edgeIntegral V S u
        DifferentiableAt ℝ f t ∧ max |f t| |deriv f t| ≤ 2*ε := by
  let v := fun q : ℝ×ℝ => RealAxis.evalRat V q.1 q.2
  let s := fun q : ℝ×ℝ => RealAxis.evalRat S q.1 q.2
  let ref := fun q => (jet v q,jet s q)
  have cv := RealAxis.evalRat_contDiff V 1
  have cs := RealAxis.evalRat_contDiff S 1
  obtain ⟨e,ep,gb⟩ := positive
  have cont (q : ℝ×ℝ) : ContinuousAt ref q :=
    (cv.continuous.continuousAt.prodMk (CompactBranch.continuousAt_input_deriv cv.contDiffAt)).prodMk
      (cs.continuous.continuousAt.prodMk (CompactBranch.continuousAt_input_deriv cs.contDiffAt))
  obtain ⟨δ,dp,est⟩ := quotient_tolerance (isCompact_Icc.prod compact) ref (fun q _ => cont q)
    (fun q hq => ep.trans_le (gb q.1 hq.1 q.2 hq.2)) hp
  refine ⟨δ,dp,?_⟩
  intro A B smooth close t ht
  apply integral_difference (F := fun q => A q/B q) (G := fun q => v q/s q)
  · intro x hx
    obtain ⟨ca,cb,cn⟩ := smooth x hx t ht
    exact ⟨ca.div cb cn.ne',cv.contDiffAt.div cs.contDiffAt (ep.trans_le (gb x hx t ht)).ne'⟩
  · intro x hx
    obtain ⟨ca,cb,cn⟩ := smooth x hx t ht
    have hit := (est (x,t) ⟨hx,ht⟩ (jet A (x,t),jet B (x,t)) (max_lt (close x hx t ht).1 (close x hx t ht).2)).le
    have df (F : ℝ×ℝ→ℝ) (c : ContDiffAt ℝ 1 F (x,t)) : DifferentiableAt ℝ (fun u => F (x,u)) t :=
      (c.comp t (f := fun u => (x,u)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    dsimp only [ref] at hit
    rw [quotient_jet (df _ ca) (df _ cb) cn.ne',quotient_jet (df _ cv.contDiffAt) (df _ cs.contDiffAt) (ep.trans_le (gb x hx t ht)).ne'] at hit
    exact hit

end Waterdrop.EdgeStability
