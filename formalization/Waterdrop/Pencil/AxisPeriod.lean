module

public import Waterdrop.Analysis.RationalAxis
public import Waterdrop.Pencil.AxisDecay

/-! The integral of (C.1) over the whole real axis equals the full complex
period of (3.1) on the original teardrop for every input on a certified window. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Complex Set MeasureTheory Filter ResidueWeights Waterdrop.UpperHalfPlane
open scoped Polynomial Topology

/-- The same Hermite quotient and logarithmic derivative occur in both
integrals. Removing the real Hermite nodes leaves only the simple roots of P. -/
theorem WindowRoots.axis_integral_eq_contour {n s L b : ℕ} {η γ τ U : ℝ} {K : ℚ}
    (roots : WindowRoots n s η γ τ U K) (positive : 0<K) (scale : τ ∈ Ioo 0 1)
    {j : ℕ} (hj : j≤n) {u : ℝ} (hu : |u|≤U)
    (ht : windowInput n j η u ∈ Icc 0 (1/2:ℝ)) (hb : L+1 ≤ b) (R G : ℂ[X]) (c : ℝ)
    (inv : lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*G-1)
    (decay : QuadraticDecay (axisRemainder n s L b η γ τ c R (windowInput n j η u))) :
    let t := windowInput n j η u
    let f := axisRemainder n s L b η γ τ c R t
    Integrable (fun x : ℝ => f x) ∧
      (∫ x : ℝ, f x) = contourIntegral K (periodForm n s L η γ τ t c R G) := by
  classical
  let t := windowInput n j η u
  let p := pencilAt n s η γ τ t
  let F := fixedPoly n s η γ τ
  let B := lift (fixedDivisor n L τ)
  let A := nodePolynomial n τ
  let jet := (HermiteJet.jet B A G R L).eval (C (t:ℂ))
  let a := I*((c*t^(L-1):ℝ):ℂ)
  let f := axisRemainder n s L b η γ τ c R t
  let ref := axisReference n s L b η γ τ c R G (t:ℂ)
  let original := periodForm n s L η γ τ t c R G
  have places := roots.root_location hj hu ht
  have p0 : p ≠ 0 := by
    intro h
    apply roots.nonreal_on_window hj hu ht 0
    change p.eval _ = 0
    simp [h]
  have F0 : F ≠ 0 := by
    intro h
    have hit : F.IsRoot 0 := by simp [h,IsRoot.def]
    exact (lt_irrefl (0:ℝ)) (roots.fixed_below 0 hit)
  have B0 : B≠0 := (((nodal_monic.pow L).mul nodal_monic).map _).ne_zero
  have clear : B ∣ R-p*jet := by
    rw [show p = F-C (t:ℂ)*A from pencilAt_eq_linear ..]
    exact HermiteJet.specialized_divisibility R L _ inv (fixedDivisor_dvd_power ..)
  obtain ⟨H,eqH⟩ := clear
  let N := H + C a*p.derivative
  have form (w : ℂ) (bw : B.eval w ≠ 0) (pw : p.eval w ≠ 0) :
      original w = N.eval w/p.eval w := by
    have atW := congrArg (eval w) eqH
    simp only [eval_sub,eval_mul] at atW
    change R.eval w/(B.eval w*p.eval w)-jet.eval w/B.eval w+a*(p.derivative.eval w/p.eval w) = _
    simp only [N,eval_add,eval_mul,eval_C]
    field_simp [bw,pw]
    linear_combination atW
  have exc : {w : ℂ | f w ≠ N.eval w/p.eval w-ref w}.Finite := by
    apply (finite_setOfPred_isRoot (mul_ne_zero (mul_ne_zero B0 F0) p0)).subset
    intro w bad
    by_contra reg
    change (B*F*p).eval w ≠ 0 at reg
    simp only [eval_mul,mul_ne_zero_iff] at reg
    have tail := periodForm_sub_reference hb R G c t w inv reg.1.1 reg.1.2 reg.2
    exact bad (tail.symm.trans (congrArg (· - ref w) (form w reg.1.1 reg.2)))
  have nonreal (z : ℂ) (hz : p.IsRoot z) : z.im ≠ 0 := by
    rcases (places z hz).2 with inside | lower
    · exact inside.1.1.ne'
    · exact lower.ne
  obtain ⟨hi,axis⟩ := integral_quotient_sub_reference p N ref f p0 (fun z hz => (places z hz).1)
    nonreal (fun w hw => (roots.reference_analytic L b c R G t hw).differentiableAt) exc decay
  have teardrop := simple_period (K := (K:ℝ)) (by exact_mod_cast positive) p N p0
    (fun z hz => (places z hz).1) (fun z hz => (places z hz).2)
  have enclosed : (p.roots.toFinset.filter (fun z => 0<z.im)) = interiorRoots K p := by
    ext z
    simp only [interiorRoots,Finset.mem_filter,Multiset.mem_toFinset,mem_roots p0]
    refine and_congr_right fun hz => ⟨fun upper => ?_,fun inside => inside.1.1⟩
    exact ((places z hz).2).resolve_right (not_lt_of_ge upper.le)
  have same : contourIntegral K original = contourIntegral K (fun w => N.eval w/p.eval w) := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply congrArg (· * deriv (contour (K:ℝ)) x)
    apply form _ (fixedDivisor_contour n L scale K x)
    intro hit
    rcases (places _ hit).2 with inside | low
    · exact contour_not_interior _ _ inside
    · exact (contour_height (by simpa [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] using hx) (K:ℝ)).not_gt low
  rw [enclosed] at axis
  exact ⟨hi,axis.trans (teardrop.symm.trans same.symm)⟩

end Waterdrop.Pencil
