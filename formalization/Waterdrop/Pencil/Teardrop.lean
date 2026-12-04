module

public import Waterdrop.Pencil.PoleWindows
public import Waterdrop.Analysis.LogPeriod

/-! The parametrized contour (2.1), avoidance of the actual pencil zeros
and disappearance of the logarithmic correction from its imaginary period. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Complex Polynomial Set
open scoped Polynomial

def contourPoly (K : ℝ) : ℂ[X] :=
  -C I*(X^2-1)*(C (1/4)+C (I*(K:ℂ))*X)

def contour (K x : ℝ) : ℂ := (contourPoly K).eval x

theorem contour_eq (K x : ℝ) : contour K x = -I*((x:ℂ)^2-1)*(1/4+I*(K:ℂ)*x) := by
  simp [contour,contourPoly]

theorem contour_coordinates (K x : ℝ) :
    (contour K x).re = -K*x*(1-x^2) ∧ (contour K x).im = (1-x^2)/4 := by
  rw [contour_eq]
  constructor <;> simp [mul_re,mul_im,pow_two] <;> ring

theorem contour_closed (K : ℝ) : contour K (-1) = contour K 1 := by
  norm_num [contour_eq]

theorem contour_smooth (K : ℝ) : ContDiff ℝ 1 (contour K) := by
  simp_rw [funext (contour_eq K)]
  have c : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)) := ofRealCLM.contDiff
  fun_prop

theorem contour_height {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (K : ℝ) : 0 ≤ (contour K x).im := by
  rw [(contour_coordinates K x).2]
  nlinarith [mul_nonneg (show 0≤1-x by linarith [hx.2]) (show 0≤1+x by linarith [hx.1])]

theorem contour_boundary_equation (K x : ℝ) :
    (contour K x).re^2 = 16*K^2*(contour K x).im^2*(1-4*(contour K x).im) := by
  rw [(contour_coordinates K x).1,(contour_coordinates K x).2]
  ring

theorem contour_not_interior (K x : ℝ) : contour K x ∉ teardropInterior K :=
  fun h => (contour_boundary_equation K x).not_lt h.2

/-- Distinct inputs on the closed parametrization can coincide only at the
two endpoints. -/
theorem contour_identifications {K : ℝ} (hK : 0<K) {x y : ℝ} (eq : contour K x = contour K y) :
    x=y ∨ (x = -1 ∧ y=1) ∨ (x=1 ∧ y = -1) := by
  have r := congrArg re eq
  have i := congrArg im eq
  rw [(contour_coordinates K x).1,(contour_coordinates K y).1] at r
  rw [(contour_coordinates K x).2,(contour_coordinates K y).2] at i
  have sq : x^2 = y^2 := by linarith
  rw [← sq] at r
  by_cases same : x=y
  · exact Or.inl same
  have ends : x^2 = 1 := by
    by_contra hn
    exact same (by apply mul_left_cancel₀ (neg_ne_zero.mpr hK.ne'); exact mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hn)) r)
  rcases sq_eq_one_iff.mp ends with h|h <;> rcases sq_eq_one_iff.mp (sq ▸ ends) with h'|h' <;> simp [h,h']

theorem WindowRoots.root_location {n s : ℕ} {η γ τ R : ℝ} {K : ℚ} (roots : WindowRoots n s η γ τ R K)
    {j : ℕ} (hj : j≤n) {u : ℝ} (hu : |u|≤R) (ht : windowInput n j η u ∈ Icc 0 (1/2:ℝ)) :
    let p := pencilAt n s η γ τ (windowInput n j η u)
    ∀ z, p.IsRoot z → p.derivative.eval z ≠ 0 ∧ (z ∈ teardropInterior K ∨ z.im<0) := by
  let C := roots.configuration _ ht
  obtain ⟨_,_,lower,every⟩ := C.outer
  dsimp only
  intro z hz
  rcases (every _).mp hz with ⟨i,hi,rfl⟩ | out
  · refine ⟨(C.moving_simple i hi).2,?_⟩
    have loc := roots.location j hj u hu i hi
    dsimp only at loc
    split at loc
    · exact Or.inl loc
    · exact Or.inr loc
  · exact ⟨(lower z out).2.1,Or.inr (lower z out).2.2.1⟩

theorem WindowRoots.contour_nonzero {n s : ℕ} {η γ τ R : ℝ} {K : ℚ} (roots : WindowRoots n s η γ τ R K)
    (range : ∀ j≤n, ∀ u : ℝ, |u|≤R → windowInput n j η u ∈ Ioo 0 (1/2:ℝ))
    {j : ℕ} (hj : j≤n) {u : ℝ} (hu : |u|≤R) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    (pencilAt n s η γ τ (windowInput n j η u)).eval (contour K x) ≠ 0 := by
  have ht := range j hj u hu
  intro hz
  rcases (roots.root_location hj hu ⟨ht.1.le,ht.2.le⟩ _ hz).2 with inside|below
  · exact contour_not_interior K x inside
  · exact (contour_height hx K).not_gt below

/-- The correction in (3.1) contributes exactly zero to J at every real
input in each of the simultaneous windows of Lemma 2.1. -/
theorem WindowRoots.logarithmic_period {n s : ℕ} {η γ τ R : ℝ} {K : ℚ} (roots : WindowRoots n s η γ τ R K)
    (range : ∀ j≤n, ∀ u : ℝ, |u|≤R → windowInput n j η u ∈ Ioo 0 (1/2:ℝ))
    {j : ℕ} (hj : j≤n) {u : ℝ} (hu : |u|≤R) (c : ℝ) (L : ℕ) :
    let t := windowInput n j η u
    let p := pencilAt n s η γ τ t
    (∫ x in (-1:ℝ)..1, I*((c*t^(L-1):ℝ):ℂ)*(p.derivative.eval (contour K x)/p.eval (contour K x))*
      deriv (contour K) x).im = 0 :=
  LogPeriod.polynomial_correction _ _ _ (contour_smooth K) (contour_closed K)
    (fun _ hx => roots.contour_nonzero range hj hu (by simpa [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] using hx))

end Waterdrop.Pencil
