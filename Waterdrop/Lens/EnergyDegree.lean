module

public import Waterdrop.Algebra.RestrictionDegree
public import Waterdrop.Lens.TraceForms

/-! Appendix E.1. Reading the coefficient of the highest possible degree
along every rational direction gives the homogeneous energy form. The
chord also detects both partial degrees through its transverse factor. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens
open ChordExtension BottomTrace
open scoped Polynomial

def along (x y : ℚ) : Plane →+* ℚ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x*Polynomial.X, Polynomial.C y*Polynomial.X]

theorem along_degree (x y : ℚ) (P : Plane) : (along x y P).natDegree≤P.totalDegree := by
  apply RestrictionDegree.affine_line_le
  intro i
  fin_cases i <;> apply (Polynomial.natDegree_C_mul_le _ _).trans <;> simp

theorem chord_eq_along : onChord=along 1 0 := by
  simp [onChord,along]

theorem chord_degree (P : Plane) : (onChord P).natDegree≤P.totalDegree := by
  rw [chord_eq_along]
  exact along_degree ..

theorem Parameters.degree_line (p : Parameters) (k : ℕ) : (p.line k).totalDegree≤1 := by
  apply (MvPolynomial.totalDegree_add ..).trans (max_le (by rw [MvPolynomial.totalDegree_C]; omega) _)
  exact (degree_scale ..).trans ((MvPolynomial.totalDegree_sub_C_le ..).trans (degree_coordinates p).1)

theorem Parameters.degree_gap_energy (p : Parameters) (hm : 1≤p.m) (hd : p.d≤p.m) :
    p.Δ.totalDegree≤p.m ∧ p.H.totalDegree≤p.m+1 := by
  have affine (P : Plane) (h : P.totalDegree≤1) (k : ℕ) : (P^k).totalDegree≤k :=
    (MvPolynomial.totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ h).trans_eq (Nat.mul_one _))
  obtain ⟨z,Y,_⟩ := degree_coordinates p
  have gap : p.Δ.totalDegree≤p.m := (degree_scale ..).trans ((MvPolynomial.totalDegree_sub ..).trans
    (max_le ((MvPolynomial.totalDegree_add ..).trans (max_le (Y.trans hm) ((degree_scale ..).trans ((affine _ Y _).trans hd))))
      ((MvPolynomial.totalDegree_add ..).trans (max_le (affine _ z _) ((degree_scale ..).trans ((p.degree_line _).trans hm))))))
  exact ⟨gap,(MvPolynomial.totalDegree_mul ..).trans (by simpa [add_comm] using Nat.add_le_add_left gap 1)⟩

theorem along_affine_coeffs (p : Parameters) (x y : ℚ) :
    ((along x y) p.z).coeff 1=p.α*x ∧
    ((along x y) p.Y).coeff 1=slope p.α p.m*(p.α*x)+p.β*y := by
  have rc (q : ℚ) : along x y (MvPolynomial.C q)=Polynomial.C q := by simp [along]
  have rx : along x y (MvPolynomial.X 0)=Polynomial.C x*Polynomial.X := by simp [along]
  have ry : along x y (MvPolynomial.X 1)=Polynomial.C y*Polynomial.X := by simp [along]
  have z : ((along x y) p.z).coeff 1=p.α*x := by
    simp only [Parameters.z,map_add,map_one,map_mul,rc,rx,Polynomial.coeff_add,Polynomial.coeff_one,
      Polynomial.coeff_C_mul,Polynomial.coeff_X_one,one_ne_zero,ite_false,zero_add,mul_one]
  refine ⟨z,?_⟩
  simp only [Parameters.Y,Parameters.line,map_add,map_sub,map_mul,rc,ry,Polynomial.coeff_add,
    Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_C,Polynomial.coeff_X_one,
    one_ne_zero,ite_false,zero_add,mul_one,sub_zero,z]

theorem Parameters.along_gap_top (p : Parameters) (hm : 2≤p.m) (hd : p.d≤p.m) (x y : ℚ) :
    ((along x y) p.Δ).coeff p.m=p.β⁻¹*
      ((if p.d=p.m then p.θ*(slope p.α p.m*(p.α*x)+p.β*y)^p.m else 0)-(p.α*x)^p.m) := by
  have dz := (along_degree x y p.z).trans (degree_coordinates p).1
  have dY := (along_degree x y p.Y).trans (degree_coordinates p).2.1
  have zeroY := Polynomial.coeff_eq_zero_of_natDegree_lt (dY.trans_lt (by omega : 1<p.m))
  have zeroLine := Polynomial.coeff_eq_zero_of_natDegree_lt
    (((along_degree x y (p.line (p.m*p.d))).trans (p.degree_line _)).trans_lt (by omega : 1<p.m))
  obtain ⟨z,Y⟩ := along_affine_coeffs p x y
  have powZ : (((along x y) p.z)^p.m).coeff p.m=(p.α*x)^p.m := by
    simpa only [Nat.mul_one,z] using (Polynomial.coeff_pow_of_natDegree_le (m := p.m) dz)
  have powY := Polynomial.coeff_pow_eq_ite_of_natDegree_le_of_le dY
    (by simpa using hd : p.d*1≤p.m)
  have readC (q : ℚ) : along x y (MvPolynomial.C q)=Polynomial.C q := by simp [along]
  simp only [Parameters.Δ,map_mul,map_add,map_sub,map_pow,readC,Polynomial.coeff_C_mul,
    Polynomial.coeff_sub,Polynomial.coeff_add,zeroY,zeroLine,powZ,powY,Nat.mul_one,Y]
  by_cases h : p.d=p.m
  · simp [h]
  · simp [h,Ne.symm h]

/-- The degree-(m+1) energy coefficient in every direction (x,y). -/
theorem Parameters.along_energy_top (p : Parameters) (hm : 2≤p.m) (hd : p.d≤p.m) (x y : ℚ) :
    ((along x y) p.H).coeff (p.m+1)=y/p.β*
      ((p.α*x)^p.m-(if p.d=p.m then p.θ*(slope p.α p.m*(p.α*x)+p.β*y)^p.m else 0)) := by
  have axis : along x y (MvPolynomial.X 1)=Polynomial.C y*Polynomial.X := by simp [along]
  rw [Parameters.H,map_mul,map_neg,axis,neg_mul,mul_comm (Polynomial.C y*Polynomial.X),mul_comm (Polynomial.C y),
    ← mul_assoc, mul_comm _ (Polynomial.C y),Polynomial.coeff_neg,Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_X, p.along_gap_top hm hd]
  ring

/-- Polynomial equality for the top homogeneous form of the physical
energy, usable without choosing a particular direction. -/
theorem Parameters.homogeneous_energy (p : Parameters) (hm : 2≤p.m) (hd : p.d≤p.m) :
    MvPolynomial.homogeneousComponent (p.m+1) p.H=
      MvPolynomial.X 1*MvPolynomial.C p.β⁻¹*((MvPolynomial.C p.α*MvPolynomial.X 0)^p.m-
        (if p.d=p.m then MvPolynomial.C p.θ*(MvPolynomial.C (slope p.α p.m)*
          (MvPolynomial.C p.α*MvPolynomial.X 0)+MvPolynomial.C p.β*MvPolynomial.X 1)^p.m else 0)) := by
  apply MvPolynomial.funext
  intro v
  have map_eq : along (v 0) (v 1)=MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (v i)*Polynomial.X) := by
    unfold along
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [← RestrictionDegree.line_coeff,map_eq.symm,p.along_energy_top hm hd]
  split <;> simp [div_eq_mul_inv]

theorem chord_partial_x (P : Plane) : onChord (MvPolynomial.pderiv 0 P)=(onChord P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [onChord]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P i hp =>
    fin_cases i <;> simp [onChord] at hp ⊢
    simp [hp,add_comm,mul_comm]

/-- A single small-deformation condition for the degree in either region. -/
def Noncanceling (p : Parameters) : Prop :=
  p.θ*(slope p.α p.m*p.α)^p.m<p.α^p.m

theorem small_noncanceling (m d : ℕ) {α : ℚ} (ha : 0<α) :
    ∃ T>(0:ℝ), ∀ θ : ℚ, 0<θ → (θ:ℝ)<T → Noncanceling ⟨m,d,α,θ⟩ := by
  let k : ℚ := (slope α m*α)^m
  let T : ℚ := α^m/(|k|+1)
  have dp : 0 < |k|+1 := by positivity
  have pos : 0<T := div_pos (pow_pos ha _) dp
  refine ⟨T,by exact_mod_cast pos,?_⟩
  intro θ hθ hT
  have h : θ<T := by exact_mod_cast hT
  have lt := (lt_div_iff₀ dp).mp h
  exact (mul_le_mul_of_nonneg_left ((le_abs_self k).trans (by linarith)) hθ.le).trans_lt lt

theorem Parameters.energy_degrees (p : Parameters) (hm : 2≤p.m) (hd : p.d≤p.m)
    (ha : 0<p.α) (keep : Noncanceling p) :
    p.Δ.totalDegree=p.m ∧ p.H.totalDegree=p.m+1 ∧
      ∀ i : Fin 2, (MvPolynomial.pderiv i p.H).totalDegree=p.m := by
  have β : p.β≠0 := by
    have ch : (0:ℚ)<p.m.choose 2 := by exact_mod_cast Nat.choose_pos hm
    exact (mul_pos ch (sq_pos_of_pos ha)).ne'
  have top := p.along_gap_top hm hd 1 0
  rw [← chord_eq_along] at top
  have nz : (onChord p.Δ).coeff p.m≠0 := by
    rw [top]
    apply mul_ne_zero (inv_ne_zero β)
    by_cases same : p.d=p.m
    · simpa [same] using (sub_ne_zero.mpr (ne_of_lt keep))
    · simp [same,ha.ne']
  obtain ⟨gu,hu⟩ := p.degree_gap_energy (by omega) hd
  have eqc := le_antisymm ((chord_degree p.Δ).trans gu) (Polynomial.le_natDegree_of_ne_zero nz)
  have eqg := le_antisymm gu (eqc ▸ chord_degree p.Δ)
  have gapNe : p.Δ≠0 := by intro h; rw [h] at eqg; simp at eqg; omega
  have eqH : p.H.totalDegree=p.m+1 := by
    rw [Parameters.H, MvPolynomial.totalDegree_mul_of_isDomain (neg_ne_zero.mpr (MvPolynomial.X_ne_zero _)) gapNe]
    simp [eqg,add_comm]
  refine ⟨eqg,eqH,?_⟩
  intro i
  apply le_antisymm ((RestrictionDegree.partial_le _ _).trans (by omega))
  fin_cases i
  · have dh := chord_degree (MvPolynomial.pderiv 0 p.Δ)
    rw [chord_partial_x,Polynomial.natDegree_derivative,eqc] at dh
    have derivNe : MvPolynomial.pderiv 0 p.Δ≠0 := by intro h; rw [h] at dh; simp at dh; omega
    change p.m ≤ (MvPolynomial.pderiv (0:Fin 2) p.H).totalDegree
    rw [Parameters.H,MvPolynomial.pderiv_mul]
    simp only [map_neg,MvPolynomial.pderiv_X_of_ne (by decide : (1:Fin 2)≠0),neg_zero,zero_mul,zero_add]
    rw [MvPolynomial.totalDegree_mul_of_isDomain (neg_ne_zero.mpr (MvPolynomial.X_ne_zero _)) derivNe]
    simp only [MvPolynomial.totalDegree_neg,MvPolynomial.totalDegree_X]
    omega
  · have h := chord_degree (MvPolynomial.pderiv 1 p.H)
    have read : onChord (MvPolynomial.pderiv 1 p.H) = -onChord p.Δ := by
      simp [Parameters.H,onChord]
    rw [read,Polynomial.natDegree_neg,eqc] at h
    exact h

end Waterdrop.Lens
