module

public import Waterdrop.Algebra.Projection
public import PlanarDynamics.SimpleZeroBrackets
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! The two limiting readouts in §4 have precisely the stated cotangent
zeros, all simple. The final bracket conclusion includes a single margin. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Complex Set Polynomial Function
open scoped Polynomial

def readout (a : ℕ) (u : ℝ) := (((u:ℂ)+I)^a).re

def angle (a : ℕ) (j : Fin a) : ℝ := (2*(j:ℝ)+1)*Real.pi/(2*(a:ℝ))

def crossing (a : ℕ) (j : Fin a) := Real.cot (angle a j)

theorem conjugate_readout (a : ℕ) (u : ℝ) : (((u:ℂ)-I)^a).re = readout a u := by
  have e : ((u:ℂ)-I)^a = (starRingEnd ℂ) (((u:ℂ)+I)^a) := by simp [sub_eq_add_neg]
  rw [e]
  rfl

theorem angle_bounds (a : ℕ) (j : Fin a) : angle a j ∈ Ioo 0 Real.pi := by
  have ha : (0:ℝ) < a := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hj : (j:ℝ)+1 ≤ a := by exact_mod_cast j.isLt
  unfold angle
  constructor
  · positivity [Real.pi_pos]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hj Real.pi_pos.le,Real.pi_pos]

private theorem cot_decreases {x y : ℝ} (hx : x ∈ Ioo 0 Real.pi) (hy : y ∈ Ioo 0 Real.pi)
    (hxy : x < y) : Real.cot y < Real.cot x := by
  rw [Real.cot_eq_cos_div_sin,Real.cot_eq_cos_div_sin,div_lt_div_iff₀
    (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)]
  have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) (show y-x < Real.pi by linarith [hx.1,hy.2])
  rw [Real.sin_sub] at h
  linarith

theorem crossing_injective (a : ℕ) : Injective (crossing a) := by
  apply StrictAnti.injective
  intro i j hij
  apply cot_decreases (angle_bounds _ i) (angle_bounds _ j)
  have ha : (0:ℝ) < a := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  unfold angle
  apply div_lt_div_of_pos_right _ (by positivity)
  apply mul_lt_mul_of_pos_right _ Real.pi_pos
  have h : (i:ℝ) < (j:ℝ) := by exact_mod_cast hij
  linarith

theorem crossing_zero (a : ℕ) (j : Fin a) : readout a (crossing a j) = 0 := by
  let θ := angle a j
  have hs := Real.sin_pos_of_pos_of_lt_pi (angle_bounds a j).1 (angle_bounds a j).2
  change 0 < Real.sin θ at hs
  have h : ((Real.cot θ:ℂ)+I)*(Real.sin θ:ℂ) = cos θ + sin θ*I := by
    rw [Real.cot_eq_cos_div_sin,Complex.ofReal_div,← Complex.ofReal_sin,← Complex.ofReal_cos]
    have hn : (Real.sin θ:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp
  have power := congrArg (fun z : ℂ => z^a) h
  simp only [mul_pow, cos_add_sin_mul_I_pow] at power
  have hc : Real.cos ((a:ℝ)*θ) = 0 := by
    refine Real.cos_eq_zero_iff.mpr ⟨(j:ℕ),?_⟩
    have hz : (a:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
    dsimp [θ,angle]
    push_cast
    field_simp
  have re := congrArg Complex.re power
  have id : (↑a : ℂ)*(θ:ℂ) = ((a:ℝ)*θ:ℝ) := by push_cast; rfl
  rw [id,← ofReal_cos,← ofReal_sin,← ofReal_pow] at re
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_zero,sub_self,Complex.add_re,add_zero,hc] at re
  exact (mul_eq_zero.mp re).resolve_right (pow_ne_zero _ hs.ne')

theorem readout_simple {a : ℕ} (ha : 0 < a) {u : ℝ} (hz : readout a u = 0) :
    deriv (readout a) u ≠ 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  let z := (u:ℂ)+I
  have hd := (((hasDerivAt_id (u:ℂ)).add_const I).pow (d+1)).real_of_complex.deriv
  change deriv (readout (d+1)) u = _ at hd
  simp [id_eq,Complex.mul_re] at hd
  have hzn : z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [z] at this
  have hr : (z^d).re ≠ 0 := by
    intro he
    change (z^(d+1)).re = 0 at hz
    rw [pow_succ,Complex.mul_re,he] at hz
    have him : (z^d).im = 0 := by simpa [z] using hz
    apply pow_ne_zero d hzn
    exact Complex.ext (by simpa using he) (by simpa using him)
  rw [hd]
  change _ ≠ 0
  exact mul_ne_zero (by positivity) hr

theorem readout_smooth (a : ℕ) : ContDiff ℝ 1 (readout a) := by
  change ContDiff ℝ 1 (Complex.reCLM ∘ (fun x : ℝ => ((x:ℂ)+I)^a))
  exact Complex.reCLM.contDiff.comp ((Complex.ofRealCLM.contDiff.add contDiff_const).pow a)

/-- Exactly a distinct real zeros on the line; polynomial degree excludes
any others besides the analytic cotangent list. -/
theorem readout_zero_iff (a : ℕ) (u : ℝ) :
    readout a u = 0 ↔ ∃ j : Fin a, u = crossing a j := by
  classical
  let P : ℂ[X] := (X+C I)^a
  let R := Projection.realPart P
  have evalR (x : ℝ) : R.eval x = readout a x := by simp [R,P,readout]
  have degP : P.natDegree = a := by simp [P]
  have coeff (j : ℕ) : R.coeff j = (P.coeff j).re := rfl
  have mP : P.Monic := (monic_X_add_C I).pow _
  have top : R.coeff a = 1 := by rw [coeff, ← degP, coeff_natDegree, mP.leadingCoeff]; rfl
  have hR : R ≠ 0 := by intro h; simp [h] at top
  have hdeg : R.natDegree ≤ a := natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
    rw [coeff,coeff_eq_zero_of_natDegree_lt (by omega)]; rfl
  let nodes := Finset.univ.image (crossing a)
  have mem : nodes ⊆ R.roots.toFinset := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hR).mpr ((evalR _).trans (crossing_zero a j)))
  have card : nodes.card = a := by
    rw [Finset.card_image_of_injective _ (crossing_injective a),Finset.card_univ,Fintype.card_fin]
  have allRoots : nodes = R.roots.toFinset := Finset.eq_of_subset_of_card_le mem
    (card ▸ (Multiset.toFinset_card_le _).trans ((card_roots' R).trans hdeg))
  constructor
  · intro hz
    have hm : u ∈ R.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((mem_roots hR).mpr ((evalR u).trans hz))
    rw [← allRoots] at hm
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp hm
    exact ⟨j,e.symm⟩
  · rintro ⟨j,rfl⟩
    exact crossing_zero a j

theorem readout_brackets {a : ℕ} (ha : 0 < a) {l r : ℝ}
    (inside : ∀ j, crossing a j ∈ Ioo l r) :
    Nonempty (PlanarDynamics.SignedBrackets (readout a) l r (crossing a)) := by
  exact PlanarDynamics.signedBrackets_of_simple_zeros (readout_smooth a).contDiffOn _
    (crossing_injective a) inside (crossing_zero a) (fun j => readout_simple ha (crossing_zero a j))

theorem exists_readout_brackets {a : ℕ} (ha : 0 < a) :
    ∃ R : ℝ, 0 < R ∧ Nonempty (PlanarDynamics.SignedBrackets (readout a) (-R) R (crossing a)) := by
  let B := ∑ j : Fin a, |crossing a j|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  refine ⟨B+1, by linarith, readout_brackets ha ?_⟩
  intro i
  have h : |crossing a i| ≤ B := Finset.single_le_sum (fun j _ => abs_nonneg (crossing a j))
    (Finset.mem_univ i)
  exact abs_lt.mp (h.trans_lt (by linarith))

end Waterdrop.Pencil
