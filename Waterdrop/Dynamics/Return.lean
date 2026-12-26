module

public import Waterdrop.Statement
public import PlanarDynamics.SimpleZeroBrackets

@[expose] public section

/-! Equation (4.4) with signed sections of the actual polynomial ODE. -/

noncomputable section
namespace Waterdrop
open Set Hilbert16Target PlanarDynamics QuarticCompanion
open scoped ContDiff

/-- The normalization integral evaluated on a given physical flight. -/
def flightIntegral (A : Family) (path : ℝ → ℝ → Plane) (τ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ t in 0..τ y, atPoint A.ratePoly (path y t)

/-- The signed chart reads H minus its center energy on the section. Minimal
positive returns and the ODE, rather than a stipulated displacement, determine
the return map. -/
theorem section_displacement (A : Family) {ε c : ℝ}
    {S : Hilbert16.SeparatrixGap.SignedSection} {U : Set ℝ} {path : ℝ → ℝ → Plane}
    {τ : ℝ → ℝ} (h : IsSignedReturn (A.field ε) S U path τ)
    (coord : ∀ z ∈ S.image, S.coordinate z = atPoint A.H z - c) :
    EqOn (fun y => S.coordinate (path y (τ y))) (fun y => y + ε * flightIntegral A path τ y) U := by
  intro y hy
  have first := h.first y hy
  have base : S.coordinate (path y 0) = y := by
    rw [h.starts y hy, S.left_inverse y (h.input_range hy)]
  have start := coord _ first.starts
  have finish := coord _ first.returns
  have diff := A.flight_displacement first.positive.le (h.solves y hy)
  change atPoint A.H (path y (τ y)) - atPoint A.H (path y 0) =
    ε * flightIntegral A path τ y at diff
  dsimp only
  linarith

def smallThreshold (e μ L M : ℝ) : ℝ :=
  min e (min (μ/(2*L)) (2*(1+M+e*L))⁻¹)

theorem smallThreshold_pos {e μ L M : ℝ} (he : 0 < e) (hμ : 0 < μ) (hL : 0 < L)
    (hM : 0 ≤ M) : 0 < smallThreshold e μ L M := by
  simp only [smallThreshold, lt_min_iff]
  exact ⟨he, div_pos hμ (by positivity), by positivity⟩

/-- Simultaneous transfer on the disjoint brackets of the variation. The
error estimates refer to integrals of the polynomial rate along the true
return paths. Only the speed on those paths is needed to identify the
unperturbed integral with the one-form. -/
theorem cycles_from_return_integrals {ι : Type*} {a b e L M c : ℝ}
    (A : Family) (S : Hilbert16.SeparatrixGap.SignedSection)
    {variation : ℝ → ℝ} {p : ι → ℝ} (B : SignedBrackets variation a b p)
    (U : ℝ → Set ℝ) (path : ℝ → ℝ → ℝ → Plane) (τ : ℝ → ℝ → ℝ)
    (he : 0 < e) (hL : 0 < L) (hM : 0 ≤ M)
    (chart : ∀ z ∈ S.image, S.coordinate z = atPoint A.H z - c)
    (flow : ∀ ε ∈ Ioo 0 e, IsSignedReturn (A.field ε) S (U ε) (path ε) (τ ε))
    (domain : ∀ ε ∈ Ioo 0 e, ∀ i, Icc (B.left i) (B.right i) ⊆ U ε)
    (smooth : ∀ ε ∈ Ioo 0 e, ContDiffOn ℝ 1 (flightIntegral A (path ε) (τ ε)) (U ε))
    (errors : ∀ ε ∈ Ioo 0 e, ∀ i x, x ∈ Icc (B.left i) (B.right i) →
      |flightIntegral A (path ε) (τ ε) x - variation x| ≤ ε*L ∧
      |deriv (flightIntegral A (path ε) (τ ε)) x - deriv variation x| ≤ ε*L)
    (slopes : ∀ i x, x ∈ Icc (B.left i) (B.right i) → |deriv variation x| ≤ M) :
    0 < smallThreshold e B.margin L M ∧
    ∀ ε ∈ Ioo 0 (smallThreshold e B.margin L M), ∃ q : ι → ℝ,
      Function.Injective q ∧ Function.Injective (fun i => path ε (q i) '' Icc 0 (τ ε (q i))) ∧
      ∀ i, q i ∈ Ioo (B.left i) (B.right i) ∧
        HyperbolicReturn (A.field ε) (path ε (q i) '' Icc 0 (τ ε (q i))) := by
  refine ⟨smallThreshold_pos he B.positive hL hM,?_⟩
  intro ε hε
  obtain ⟨hsmall,hm,hbound⟩ : ε < e ∧ ε < B.margin/(2*L) ∧ ε < (2*(1+M+e*L))⁻¹ := by
    simpa [smallThreshold, lt_min_iff] using hε.2
  have ee : ε ∈ Ioo 0 e := ⟨hε.1,hsmall⟩
  let g := flightIntegral A (path ε) (τ ε)
  have err : ε*L < B.margin/2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2*L)).mp hm
    linarith
  let near := B.perturb (g := g)
    (fun i x hx => ((errors ε ee i x hx).1).trans_lt err)
    (fun i x hx => ((errors ε ee i x hx).2).trans_lt err)
  obtain ⟨q,hinj,hq⟩ := near.simple_zeros
    (fun i => (smooth ε ee).continuousOn.mono (domain ε ee i))
  have hi (i : ι) : q i ∈ Ioo (B.left i) (B.right i) := (hq i).1
  have hmem (i : ι) := domain ε ee i (Ioo_subset_Icc_self (hi i))
  have ret := flow ε ee
  have displ := section_displacement A ret chart
  have fixed (i : ι) : S.coordinate (path ε (q i) (τ ε (q i))) = q i := by
    have h := displ (hmem i)
    change S.coordinate (path ε (q i) (τ ε (q i))) = q i + ε * g (q i) at h
    simpa [(hq i).2.1] using h
  refine ⟨q,hinj,ret.injective_cycle_images q hinj hmem fixed,?_⟩
  intro i
  have derivative := deriv_return_of_normalized ret.open_domain (hmem i) (smooth ε ee) displ
  have hl : -(M+e*L) ≤ deriv g (q i) := by
    have hd := (abs_le.mp (errors ε ee i (q i) (Ioo_subset_Icc_self (hi i))).2).1
    have hf := (abs_le.mp (slopes i (q i) (Ioo_subset_Icc_self (hi i)))).1
    change -(ε*L) ≤ deriv g (q i) - deriv variation (q i) at hd
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall.le) hL.le]
  have prod : ε*(2*(1+M+e*L)) < 1 := by
    rw [← one_div] at hbound
    exact (lt_div_iff₀ (by positivity)).mp hbound
  have hpos : 0 < 1 + ε * deriv g (q i) := by
    nlinarith [mul_le_mul_of_nonneg_left hl hε.1.le,hε.1]
  refine ⟨hi i,S,U ε,path ε,τ ε,q i,ret,hmem i,fixed i,?_,rfl⟩
  rw [derivative,abs_of_pos hpos]
  have nz := mul_ne_zero hε.1.ne' (hq i).2.2
  change 1 + ε * deriv g (q i) ≠ 1
  simpa only [ne_eq,add_eq_left] using nz

end Waterdrop
