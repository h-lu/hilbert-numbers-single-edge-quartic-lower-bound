module

public import Waterdrop.Algebra.Projection

/-! Exact polynomial divisibility and evaluation of the projected differential
on the real axis, prior to making the energy substitution. -/

@[expose] public noncomputable section

namespace Waterdrop.RealAxis

open Polynomial Lagrange HermiteJet ResidueWeights ReducedBlocks Projection
open scoped Polynomial BigOperators ComplexConjugate

/-- Bivariate evaluation in the order of a spatial coordinate and an input. -/
def readPoint {K : Type*} [CommRing K] (x t : K) : K[X][X] →+* K :=
  (evalRingHom t).comp (mapRingHom (evalRingHom x))

/-- Evaluate a bivariate rational polynomial in real spatial and input coordinates. -/
def evalRat (p : ℚ[X][X]) (x t : ℝ) : ℝ :=
  readPoint x t (p.map (mapRingHom (Rat.castHom ℝ)))

@[simp] theorem read_constant {K : Type*} [CommRing K] (p : K[X]) (x t : K) :
    readPoint x t (C p) = p.eval x := by simp [readPoint]

@[simp] theorem read_input {K : Type*} [CommRing K] (x t : K) :
    readPoint x t X = t := by simp [readPoint]

theorem ext_on_plane (p q : ℝ[X][X]) (h : ∀ x t : ℝ, readPoint x t p = readPoint x t q) :
    p = q := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  apply Polynomial.funext
  intro x
  have eqn : p.map (evalRingHom x) = q.map (evalRingHom x) :=
    Polynomial.funext (h x)
  simpa [coeff_map] using congrArg (fun r : ℝ[X] ↦ r.coeff i) eqn

def imaginaryOuter (p : ℂ[X][X]) : ℝ[X][X] :=
  ⟨p.coeff.mapRange imag (by ext i; simp)⟩

@[simp] theorem imaginaryOuter_coeff (p : ℂ[X][X]) (i : ℕ) :
    (imaginaryOuter p).coeff i = imag (p.coeff i) := rfl

theorem read_imaginary (p : ℂ[X][X]) (x t : ℝ) :
    readPoint x t (imaginaryOuter p) = (readPoint (↑x : ℂ) (↑t : ℂ) p).im := by
  have h : (imaginaryOuter p).map (evalRingHom x) = imag (p.map (evalRingHom (↑x : ℂ))) := by
    ext i; simp [coeff_map]
  change (((imaginaryOuter p).map (evalRingHom x)).eval t) = _
  rw [h, eval_imag]
  rfl

theorem imaginaryOuter_jet (A B R : ℝ[X]) (G : ℂ[X]) (L : ℕ) :
    imaginaryOuter (jet (lift B) (lift A) G (lift R) L) = imaginaryJet A B G R L := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [imaginaryOuter_coeff, imaginaryJet_coeff]
  have hz : imag 0 = 0 := by ext n; simp
  simp [jet, apply_ite imag, hz]

theorem read_speed (A : ℝ[X]) (F : ℂ[X]) (x t : ℝ) :
    readPoint x t (speed A F) = Complex.normSq (F.eval ↑x-↑t*(↑(A.eval x) : ℂ)) := by
  simp [readPoint, speed, quadratic, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]
  ring

theorem derivative_realPart (p : ℂ[X]) :
    (realPart p).derivative = realPart p.derivative := by
  ext i
  change _ = (p.derivative.coeff i).re
  rw [coeff_derivative, coeff_derivative]
  change (p.coeff (i+1)).re * _ = _
  simp [Complex.mul_re]

theorem read_speedDerivative (A : ℝ[X]) (F : ℂ[X]) (x t : ℝ) :
    readPoint x t (speedDerivative A F) =
      2 * ((F.derivative.eval ↑x - ↑t*(↑(A.derivative.eval x) : ℂ)) *
        conj (F.eval ↑x - ↑t*(↑(A.eval x) : ℂ))).re := by
  simp [readPoint, speedDerivative, quadratic, derivative_sq, derivative_mul,
    derivative_imag, derivative_realPart, Complex.mul_re, Complex.mul_im]
  ring

/-- Bivariate numerator in the fraction on the right of (3.2), before
division by the real nodal polynomial. -/
def raw (A B R : ℝ[X]) (F G : ℂ[X]) (L : ℕ) : ℝ[X][X] :=
  -C (R*imag F) - speed A F * imaginaryJet A B G R L

private theorem conjugate_eval (F : ℂ[X]) (x : ℝ) :
    (F.map (starRingEnd ℂ)).eval ↑x = conj (F.eval ↑x) := by
  simpa using eval_map_apply (p := F) (starRingEnd ℂ) (↑x : ℂ)

private theorem scalar_projection (r a t : ℝ) (f z : ℂ) :
    ((↑r - (f-↑t*↑a)*z)*conj (f-↑t*↑a)).im =
      -(r*f.im)-Complex.normSq (f-↑t*↑a)*z.im := by
  simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
  ring

theorem raw_eq_imaginary_product (A B R : ℝ[X]) (F G : ℂ[X]) (L : ℕ) :
    let p := C F-X*C (lift A)
    let pc := C (F.map (starRingEnd ℂ))-X*C (lift A)
    raw A B R F G L =
      imaginaryOuter ((C (lift R)-p*jet (lift B) (lift A) G (lift R) L)*pc) := by
  apply ext_on_plane
  intro x t
  rw [read_imaginary, raw, ← imaginaryOuter_jet]
  simp only [map_sub, map_neg, map_mul, read_constant, eval_imag,
    read_speed, read_imaginary, read_input, eval_lift, conjugate_eval]
  rw [← scalar_projection]
  simp

/-- The numerator in (3.2) before adding the logarithmic correction is
divisible by `B` in every input coefficient. -/
theorem spatial_divisibility {A B : ℝ[X]} (R : ℝ[X]) {F G : ℂ[X]} (L : ℕ)
    (hinv : lift B ∣ F*G - 1) (hpow : B ∣ A^(L+1)) (i : ℕ) :
    B ∣ (raw A B R F G L).coeff i := by
  let p := C F-X*C (lift A)
  let pc := C (F.map (starRingEnd ℂ))-X*C (lift A)
  let j := jet (lift B) (lift A) G (lift R) L
  let m := AdjoinRoot.mk (lift B)
  have hn : lift B ∣ (lift A)^(L+1) := by
    obtain ⟨u, hu⟩ := hpow
    exact ⟨lift u, by simpa [lift] using congrArg lift hu⟩
  have hc : (p*j-C (lift R)).map m = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    rw [coeff_map, coeff_zero]
    exact AdjoinRoot.mk_eq_zero.mpr (clears_fixed_poles (lift R) L (inverse_dvd_iff.mp hinv) hn k)
  have hx : ((C (lift R)-p*j)*pc).map m = 0 := by
    rw [← neg_sub, Polynomial.map_mul, Polynomial.map_neg, hc, neg_zero, zero_mul]
  have he := congrArg (fun q : (AdjoinRoot (lift B))[X] ↦ q.coeff i) hx
  simp only [coeff_map, coeff_zero] at he
  obtain ⟨u, hu⟩ := AdjoinRoot.mk_eq_zero.mp he
  rw [raw_eq_imaginary_product, imaginaryOuter_coeff]
  exact ⟨imag u, by rw [show ((C (lift R)-p*j)*pc).coeff i = lift B*u from hu, imag_mul_lift]⟩

def divideCoeffs (B : ℝ[X]) (p : ℝ[X][X]) : ℝ[X][X] :=
  ⟨p.coeff.mapRange (· /ₘ B) (zero_divByMonic _)⟩

def projected (A B R : ℝ[X]) (F G : ℂ[X]) (c : ℝ) (L : ℕ) : ℝ[X][X] :=
  divideCoeffs B (raw A B R F G L) + C (C (c/2)) * (X^(L-1)*speedDerivative A F)

theorem projected_coeff (A B R : ℝ[X]) (F G : ℂ[X]) (c : ℝ) (L i : ℕ) :
    (projected A B R F G c L).coeff i = projectedCoeff A B R F G c L i := by
  rw [projected, coeff_add]
  rfl

theorem clear_projected {A B : ℝ[X]} (R : ℝ[X]) {F G : ℂ[X]} (c : ℝ) (L : ℕ)
    (hB : B.Monic) (hinv : lift B ∣ F*G-1) (hpow : B ∣ A^(L+1)) :
    C B * projected A B R F G c L =
      raw A B R F G L + C B * (C (C (c/2))*(X^(L-1)*speedDerivative A F)) := by
  rw [projected, mul_add]
  congr 1
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [coeff_C_mul]
  change B*((raw A B R F G L).coeff i /ₘ B) = _
  obtain ⟨u, hu⟩ := spatial_divisibility R L hinv hpow i
  rw [hu, mul_divByMonic_cancel_left _ hB]

/-- The evaluation of a projected imaginary differential after clearing its
two real denominators. -/
private theorem scalar_ratio (p dp z : ℂ) (r b g v : ℝ) (hb : b ≠ 0) (hp : p ≠ 0)
    (hv : b*v = -(r*p.im)-Complex.normSq p*z.im + b*(g/2)*(2*(dp*conj p).re)) :
    v/Complex.normSq p =
      (↑r / ((↑b : ℂ)*p) - z/↑b + Complex.I*↑g*dp/p).im := by
  have hn := Complex.normSq_eq_zero.not.mpr hp
  rw [show (↑r : ℂ) / (↑b*p) = (↑(r/b) : ℂ)/p by push_cast; ring,
    show Complex.I*↑g*dp/p = Complex.I*↑g*(dp/p) by ring]
  rw [Complex.add_im, Complex.sub_im, Complex.div_ofReal_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
    zero_add, sub_zero, Complex.div_im, Complex.div_re]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hv
  field_simp [hb, hn] at hv ⊢
  linear_combination hv

/-- Equations (3.1)–(3.2) on the real axis wherever the original rational
formula is defined. The quotient on the left extends across the fixed
nodes whenever the speed stays nonzero there. -/
theorem real_axis_identity {A B : ℝ[X]} (R : ℝ[X]) {F G : ℂ[X]} (c : ℝ) (L : ℕ)
    (hB : B.Monic) (hinv : lift B ∣ F*G-1) (hpow : B ∣ A^(L+1)) (x t : ℝ)
    (hb : B.eval x ≠ 0) (hp : F.eval ↑x - ↑t*(↑(A.eval x) : ℂ) ≠ 0) :
    let p := F.eval ↑x - ↑t*(↑(A.eval x) : ℂ)
    let dp := F.derivative.eval ↑x - ↑t*(↑(A.derivative.eval x) : ℂ)
    let series := readPoint (↑x : ℂ) (↑t : ℂ) (jet (lift B) (lift A) G (lift R) L)
    readPoint x t (projected A B R F G c L) / readPoint x t (speed A F) =
      ((↑(R.eval x) : ℂ) / (↑(B.eval x)*p) - series/↑(B.eval x)
        + Complex.I*↑(c*t^(L-1))*dp/p).im := by
  dsimp only
  rw [read_speed]
  apply scalar_ratio _ _ _ _ _ _ _ hb hp
  have e := congrArg (readPoint x t) (clear_projected R c L hB hinv hpow)
  simp only [raw, ← imaginaryOuter_jet, map_add, map_neg, map_sub, map_mul, map_pow,
    read_constant, read_input, eval_C, eval_imag, read_imaginary, read_speed, read_speedDerivative] at e
  simp only [map_sub, map_mul, Complex.sub_im, Complex.mul_im, Complex.ofReal_im, mul_zero,
    zero_mul, sub_zero, add_zero]
  linear_combination e

/-- The logarithmic derivative adds no real residue at a simple moving zero
of the pencil. The denominator `dp` is the derivative of the pencil there. -/
theorem real_log_residue (g : ℝ) (dp : ℂ) (hd : dp ≠ 0) :
    (Complex.I * ↑g * dp / dp).re = 0 := by
  rw [mul_div_cancel_right₀ _ hd]
  simp

end Waterdrop.RealAxis
