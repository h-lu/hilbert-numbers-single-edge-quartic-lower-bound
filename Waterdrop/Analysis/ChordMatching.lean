module

public import Waterdrop.Analysis.ChordKernel
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The finite real chord system and rational approximation after fixing a
spatial scale with nonsingular moment matrix. -/

@[expose] public noncomputable section
namespace Waterdrop.ChordKernel
open Polynomial Set MeasureTheory Matrix
open scoped Polynomial

/-- Rows are translation orders and columns are spatial monomials. -/
def momentMatrix (b : ℕ) (ξ : ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  fun j a => ∫ x in (-1:ℝ)..1, x^(a:ℕ)*coefficient j (ξ*x)

def profilePolynomial {K : Type*} [CommRing K] {b : ℕ} (u : Fin b → K) : K[X] :=
  ∑ a, C (u a)*X^(a:ℕ)

private theorem poly_degree {K : Type*} [CommRing K] {b : ℕ} (u : Fin b → K) :
    (profilePolynomial u).degree < (b : WithBot ℕ) :=
  (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe b)).mpr
    (fun a _ => (degree_C_mul_X_pow_le ..).trans_lt (WithBot.coe_lt_coe.mpr a.isLt)))

private theorem eval_poly {K : Type*} [CommRing K] {b : ℕ} (u : Fin b → K) (x : K) :
    (profilePolynomial u).eval x = ∑ a, u a*x^(a:ℕ) := by simp only [profilePolynomial,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

private theorem poly_bound {b : ℕ} (u : Fin b → ℝ) {x : ℝ} (hx : |x|≤1) :
    |(profilePolynomial u).eval x| ≤ ∑ a, |u a| := by
  rw [eval_poly]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a _ => by
    rw [abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg x) hx))

private theorem poly_moment {b : ℕ} (ξ : ℝ) (u : Fin b → ℝ) (j : Fin b) :
    (∫ x in (-1:ℝ)..1, (profilePolynomial u).eval x*coefficient j (ξ*x)) = ((momentMatrix b ξ)*ᵥu) j := by
  have hc : Continuous (coefficient j) := by
    unfold coefficient
    fun_prop (disch := intro x h; simpa using congrArg Complex.im h)
  let f := fun (a : Fin b) (x : ℝ) => u a*(x^(a:ℕ)*coefficient j (ξ*x))
  have hi (a : Fin b) : Continuous (f a) :=
    continuous_const.mul ((continuous_id.pow _).mul (hc.comp (continuous_const.mul continuous_id)))
  have eqn (x : ℝ) : (profilePolynomial u).eval x*coefficient j (ξ*x) = ∑ a, f a x := by
    rw [eval_poly,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => mul_assoc ..
  simp_rw [eqn]
  rw [intervalIntegral.integral_finsetSum fun a _ => (hi a).intervalIntegrable _ _]
  simp only [f,intervalIntegral.integral_const_mul,mulVec,dotProduct,momentMatrix]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-- Exact matching of the first b powers of t with a controlled real profile.
The same bound works for every translation scale in (0,1]. -/
theorem matching_profile {b : ℕ} (hb : 0<b) (ξ : ℝ) (rank : (momentMatrix b ξ).det ≠ 0)
    (P : ℝ[X]) (degree : P.degree < (b : WithBot ℕ)) :
    ∃ B > (0:ℝ), ∀ ℓ ∈ Ioc (0:ℝ) 1, ∃ u : Fin b → ℝ,
      (profilePolynomial u).degree < (b : WithBot ℕ) ∧
      (∀ x ∈ Icc (-1:ℝ) 1, |(profilePolynomial u).eval x|≤B/ℓ^(b-1)) ∧
      truncatedReadout b (profilePolynomial u).eval ξ ℓ = P.eval := by
  let M := momentMatrix b ξ
  let bound := fun a : Fin b => ∑ j : Fin b, |M⁻¹ a j| * |P.coeff j|
  let B := 1+∑ a, bound a
  have nonneg (a : Fin b) : 0≤bound a := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨B,add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun a _ => nonneg a),?_⟩
  intro ℓ hℓ
  let v := fun j : Fin b => P.coeff j*ℓ^(b-1-j)
  let z := M⁻¹*ᵥv
  let d := ℓ^(b-1)
  let u := fun a => z a/d
  have dp : 0<d := pow_pos hℓ.1 _
  have solve : M*ᵥz=v := by rw [show z = _ from rfl,mulVec_mulVec,mul_nonsing_inv M (isUnit_iff_ne_zero.mpr rank),one_mulVec]
  have cap (a : Fin b) : |z a| ≤ bound a := by
    change |∑ j, M⁻¹ a j*v j| ≤ bound a
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro j _
    dsimp [v]
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos hℓ.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hℓ.1.le hℓ.2)) (abs_nonneg _)
  refine ⟨u,poly_degree _,fun x hx => (poly_bound u (abs_le.mpr hx)).trans ?_,?_⟩
  · simp only [u,abs_div,abs_of_pos dp,← Finset.sum_div]
    exact div_le_div_of_nonneg_right ((Finset.sum_le_sum (fun a _ => cap a)).trans (le_add_of_nonneg_left zero_le_one)) dp.le
  · have deg : P.natDegree < b := by
      by_cases zero : P=0
      · simpa [zero] using hb
      exact (natDegree_lt_iff_degree_lt zero).mpr degree
    funext t
    rw [truncatedReadout,← Fin.sum_univ_eq_sum_range,P.eval_eq_sum_range' deg,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    have scaled : (M*ᵥu) j = v j/d := by
      rw [← solve]
      change (∑ a, M j a*(z a/d)) = (∑ a, M j a*z a)/d
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => mul_div_assoc .. |>.symm
    have exp : (j:ℕ)+(b-1-j)=b-1 := by omega
    have scale : ℓ^(j:ℕ)*ℓ^(b-1-j) = d := by rw [← pow_add,exp]
    rw [poly_moment,scaled]
    dsimp only [v]
    rw [mul_pow,← mul_div_assoc,div_eq_iff dp.ne']
    linear_combination (t^(j:ℕ)*P.coeff j)*scale

theorem rational_near {b : ℕ} (hb : 0<b) (u : Fin b → ℝ) {δ : ℝ} (pos : 0<δ) :
    ∃ T : ℚ[X], T.degree < (b : WithBot ℕ) ∧ ∀ x ∈ Icc (-1:ℝ) 1,
      |(T.map (Rat.castHom ℝ)).eval x-(profilePolynomial u).eval x| ≤ δ := by
  have bp : 0<(b:ℝ) := by exact_mod_cast hb
  choose q lower upper using fun i => exists_rat_btwn (lt_add_of_pos_right (u i) (div_pos pos bp))
  refine ⟨profilePolynomial q,poly_degree _,?_⟩
  intro x hx
  have val : ((profilePolynomial q).map (Rat.castHom ℝ)).eval x = ∑ a, (q a:ℝ)*x^(a:ℕ) := by
    simp only [profilePolynomial,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
      eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Rat.coe_castHom]
  rw [val,eval_poly,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a : Fin b, |(q a:ℝ)*x^(a:ℕ)-u a*x^(a:ℕ)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _a : Fin b, δ/b := by
      apply Finset.sum_le_sum
      intro a _
      rw [← sub_mul,abs_mul,abs_pow,abs_of_pos (sub_pos.mpr (lower a))]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr (lower a).le)
        (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx))).trans (by linarith [upper a])
    _ = δ := by simp; field_simp

private theorem readout_sub (V W : ℝ → ℝ) (hv : Continuous V) (hw : Continuous W) (ξ ℓ t : ℝ) :
    readout (fun x => V x-W x) ξ ℓ t = readout V ξ ℓ t-readout W ξ ℓ t := by
  have hk : Continuous (fun x => kernel (ξ*x-ℓ*t)) := by
    dsimp only [kernel]
    fun_prop (disch := intro x; positivity)
  simp only [readout,sub_mul]
  exact intervalIntegral.integral_sub ((hv.mul hk).intervalIntegrable _ _) ((hw.mul hk).intervalIntegrable _ _)

/-- At any rational spatial scale with nonsingular moment matrix,
one rational polynomial of degree less than b approximates the given real
reference to prescribed C¹ accuracy throughout the closed input interval. -/
theorem rational_readout_of_det_ne_zero {b : ℕ} (hb : 0<b) (ξ : ℚ)
    (rank : (momentMatrix b ξ).det≠0) (P : ℝ[X]) (degree : P.degree < (b : WithBot ℕ))
    {ε : ℝ} (tol : 0<ε) :
    ∃ ℓ : ℚ, 0<ℓ ∧ (ℓ:ℝ)<1/2 ∧ ∃ T : ℚ[X], T.degree < (b : WithBot ℕ) ∧
      let E := fun t => readout (T.map (Rat.castHom ℝ)).eval ξ ℓ t-P.eval t
      ∃ e < ε, ∀ t ∈ Icc (-1/2:ℝ) (1/2), DifferentiableAt ℝ E t ∧ max |E t| |deriv E t| ≤ e := by
  obtain ⟨B,Bp,profiles⟩ := matching_profile hb (ξ:ℝ) rank P degree
  have den : 0<8*B*((b:ℝ)+1) := by positivity
  obtain ⟨ℓ,pos,small⟩ := exists_rat_btwn (lt_min (by norm_num : 0<(1/2:ℝ)) (div_pos tol den))
  obtain ⟨half,size⟩ := lt_min_iff.mp small
  have hℓ : (ℓ:ℝ) ∈ Icc 0 1 := ⟨pos.le,by linarith⟩
  obtain ⟨u,_,ub,matchCoeff⟩ := profiles (ℓ:ℝ) ⟨pos,hℓ.2⟩
  let W := (profilePolynomial u).eval
  obtain ⟨T,degT,near⟩ := rational_near hb u (div_pos tol (by norm_num : (0:ℝ)<8))
  let V := (T.map (Rat.castHom ℝ)).eval
  let X := fun t => readout W ξ ℓ t-P.eval t
  let Y := readout (fun x => V x-W x) ξ ℓ
  let d := (ℓ:ℝ)^(b-1)
  have dp : 0<d := pow_pos pos _
  have power : (ℓ:ℝ)^b = d*ℓ := by rw [show b = (b-1)+1 by omega] at ⊢; simp [d,pow_succ]
  have scaled : 2*(B/d)*(ℓ:ℝ)^b = 2*B*ℓ := by rw [power]; field_simp
  have rate : 2*B*ℓ*((b:ℝ)+1) < ε/2 := by linarith only [(lt_div_iff₀ den).mp size,tol]
  have valRate : 2*B*ℓ < ε/2 := (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg b) : 1≤(b:ℝ)+1)).trans_lt rate
  have sum (t : ℝ) : readout V ξ ℓ t-P.eval t = X t+Y t := by
    dsimp only [X,Y]
    rw [readout_sub V W (Polynomial.continuous _) (Polynomial.continuous _)]
    ring
  refine ⟨ℓ,by exact_mod_cast pos,half,T,degT,3*ε/4,by linarith,?_⟩
  intro t ht
  have absT : |t|≤1/2 := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
  obtain ⟨dx,vx,sx⟩ := readout_C1_remainder b W (Polynomial.continuous _) ξ hℓ (div_nonneg Bp.le dp.le) ub t absT
  change truncatedReadout b W ξ (ℓ:ℝ) = P.eval at matchCoeff
  simp only [matchCoeff,scaled] at dx vx sx
  obtain ⟨dy,vy,sy⟩ := readout_C1_remainder 0 (fun x => V x-W x)
    ((Polynomial.continuous _).sub (Polynomial.continuous _)) ξ hℓ (by positivity : 0≤ε/8) near t absT
  simp only [truncatedReadout,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one,
    Nat.cast_zero,zero_add] at dy vy sy
  change DifferentiableAt ℝ (fun t => readout V ξ ℓ t-P.eval t) t ∧ _
  rw [funext sum]
  refine ⟨dx.add dy,max_le ?_ ?_⟩
  · apply (abs_add_le ..).trans
    linarith only [vx,vy,valRate]
  · rw [deriv_fun_add dx dy]
    apply (abs_add_le ..).trans
    linarith only [sx,sy,rate]

end Waterdrop.ChordKernel
