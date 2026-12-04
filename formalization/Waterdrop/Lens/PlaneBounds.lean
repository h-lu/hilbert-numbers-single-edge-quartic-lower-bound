module

public import Waterdrop.Lens.ChordExtension
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! Growth with the total degree and bounded vertical differences of rational
planar polynomials. The constants apply uniformly in both spatial variables. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.PlaneBounds
open ChordExtension Finset Set

theorem growth (P : Plane) :
    ∃ C > (0:ℝ), ∀ z y v : ℝ, 1≤v → |z|≤v → |y|≤v →
      |point z y P| ≤ C*v^P.totalDegree := by
  let K := ∑ d ∈ P.support, |(P.coeff d:ℝ)|
  have kp : 0≤K := sum_nonneg fun i _ => abs_nonneg _
  refine ⟨K+1,by linarith,?_⟩
  intro z y v hv hz hy
  have vp : 0≤v := by linarith
  change |P.eval₂ (Rat.castHom ℝ) ![z,y]|≤_
  rw [MvPolynomial.eval₂_eq']
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ d ∈ P.support, |(P.coeff d:ℝ)| * v^P.totalDegree := by
      apply sum_le_sum
      intro d hd
      have h := MvPolynomial.le_totalDegree hd
      rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h
      simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Rat.coe_castHom,
        abs_mul,abs_pow]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hz _) (pow_le_pow_left₀ (abs_nonneg _) hy _)
        (pow_nonneg (abs_nonneg _) _) (pow_nonneg vp _)).trans (by rw [← pow_add]; exact pow_le_pow_right₀ hv h)
    _ = K*v^P.totalDegree := by rw [← sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg vp _)

theorem point_X₀ (z y : ℝ) : point z y (MvPolynomial.X 0)=z := by simp [point]
theorem point_X₁ (z y : ℝ) : point z y (MvPolynomial.X 1)=y := by simp [point]

theorem continuous_point (P : Plane) : Continuous (fun z : ℝ×ℝ => point z.1 z.2 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [point] using (continuous_const : Continuous (fun _ : ℝ×ℝ => (a:ℝ)))
  | add P Q hp hq => simp only [map_add]; exact continuous_add.comp (hp.prodMk hq)
  | mul_X P i h =>
    have cases : i=0 ∨ i=1 := by omega
    rcases cases with rfl|rfl
    · simp only [map_mul,point_X₀]; exact continuous_mul.comp (h.prodMk continuous_fst)
    · simp only [map_mul,point_X₁]; exact continuous_mul.comp (h.prodMk continuous_snd)

private theorem vertical_factor (P : Plane) (g : ℝ → ℝ) (cg : Continuous g) :
    ∃ f : ℝ×ℝ → ℝ, Continuous f ∧ ∀ z y,
      point z y P-point z (g z) P=(y-g z)*f (z,y) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0,continuous_const,fun z y => by simp [point]⟩
  | add P Q hP hQ =>
    obtain ⟨f,cf,p⟩ := hP
    obtain ⟨h,ch,q⟩ := hQ
    exact ⟨f+h,cf.add ch,fun z y => by simp only [map_add,Pi.add_apply]; linear_combination p z y+q z y⟩
  | mul_X P i h =>
    obtain ⟨f,cf,p⟩ := h
    have cases : i=0 ∨ i=1 := by omega
    rcases cases with rfl|rfl
    · refine ⟨fun s => f s*s.1,cf.mul continuous_fst,?_⟩
      intro z y
      simp only [map_mul,point_X₀]
      linear_combination z*p z y
    · have cs : Continuous (fun s : ℝ×ℝ => (s.1,g s.1)) := continuous_fst.prodMk (cg.comp continuous_fst)
      have cc := (continuous_point P).comp cs
      have cgraph : Continuous (fun s : ℝ×ℝ => point s.1 (g s.1) P) := by simpa only [Function.comp_def] using cc
      refine ⟨fun s => f s*s.2+point s.1 (g s.1) P,?_,?_⟩
      · simpa only [Pi.add_def,Pi.mul_def] using ((cf.mul continuous_snd).add cgraph)

      · intro z y
        simp only [map_mul,point_X₁]
        linear_combination y*p z y

/-- A compact-box Lipschitz constant against an arbitrary continuous graph.
The vertical divided difference extends to graph points. -/
theorem vertical (P : Plane) (g : ℝ → ℝ) (cg : Continuous g) (B : ℝ) :
    ∃ C > (0:ℝ), ∀ z y : ℝ, |z|≤B → |y|≤B →
      |point z y P-point z (g z) P|≤C*|y-g z| := by
  obtain ⟨f,cf,eqn⟩ := vertical_factor P g cg
  obtain ⟨c,bnd⟩ := ((isCompact_Icc (a := -B) (b := B)).prod (isCompact_Icc (a := -B) (b := B))).bddAbove_image cf.abs.continuousOn
  refine ⟨max 1 c,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro z y hz hy
  have h := bnd (mem_image_of_mem (fun q => |f q|) (show (z,y)∈Icc (-B) B ×ˢ Icc (-B) B from ⟨abs_le.mp hz,abs_le.mp hy⟩))
  rw [eqn,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (h.trans (le_max_right ..)) (abs_nonneg _)

end Waterdrop.Lens.PlaneBounds
