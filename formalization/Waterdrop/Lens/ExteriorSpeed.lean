module

public import Waterdrop.Lens.SpeedDegree

/-! Coercivity of the plane-positive speed before energy substitution.
Half of the positive radial constant block is kept as a lower bound
uniformly in the input and direction. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.SpeedBarrier
open ChordExtension BottomTrace PlaneBounds

theorem physical_box_control (p : Parameters) (hm : 2≤p.m) (ha : 0<p.α) :
    ∃ C>0, ∀ x y, boxSize x y≤C*boxSize x (point x y p.Y) := by
  obtain ⟨K,kp,grow⟩ := growth (p.line p.m)
  let β := scaleY p.m p.α
  have bp : 0<β := scaleY_pos hm ha
  let C := max 1 ((1+K)/β)
  refine ⟨C,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro x y
  let Y := point x y p.Y
  let b := boxSize x Y
  have one : 1≤b := le_max_left ..
  have xb : |x|≤b := (le_max_left ..).trans (le_max_right ..)
  have yb : |Y|≤b := (le_max_right ..).trans (le_max_right ..)
  have h := grow x 0 b one xb (by simpa using zero_le_one.trans one)
  have low : |point x 0 (p.line p.m)|≤K*b := by
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (p.degree_line p.m)) kp.le)
  have eq : β*y=Y-point x 0 (p.line p.m) := by
    dsimp [Y,β]
    simp [point,Parameters.Y,Parameters.β,Parameters.line,Parameters.z,scaleY]
  have by' : |y|≤((1+K)/β)*b := by
    have sy : β*|y|≤b+K*b := calc
      _ = |β*y| := by rw [abs_mul,abs_of_pos bp]
      _ ≤ _ := eq ▸ (abs_sub ..).trans (add_le_add yb low)
    rw [div_mul_eq_mul_div,le_div_iff₀ bp]
    linarith only [sy]
  have self : b≤C*b := le_mul_of_one_le_left (zero_le_one.trans one) (le_max_left ..)
  exact max_le (one.trans self) (max_le (xb.trans self) (by'.trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans one))))

theorem exterior_speed (p : Parameters) (hm : 2≤p.m) (ha : 0<p.α) (cap : p.α≤1)
    {r E : ℕ} (er : Even r) (hr : 0<r) (ρ : ℚ) (rp : 0<ρ) (N k : ℕ) (ξ ℓ : ℚ)
    (V : Fin 3→Plane) (cost : ∀ i, (V i).totalDegree≤r+(2-i.val)*E-1) :
    let U := extendedBlock p r E 2 ρ N V
    let S := extend k 2 p.Δ (quadraticFamily U) (ChordKernel.chordSpeed ξ ℓ)
    ∃ c>0, ∃ B>0, ∀ x y t : ℝ, B≤boxSize x y → c*(boxSize x y)^(r+2*E)≤atInput x y t S := by
  intro U S
  let D := fun i : Fin 3 => r+(2-i.val)*E
  have d0 : D 0=r+2*E := by simp [D]
  have d1 : D 1=r+E := by simp [D]
  have d2 : D 2=r := by simp [D]
  have parity : Even (D 0) := d0 ▸ er.add (even_two_mul E)
  have pos : 0<(ρ:ℝ) := by exact_mod_cast rp
  obtain ⟨B,bp,out⟩ := exterior_positive V D cost (fun i => by dsimp [D]; omega)
    (by rw [d0,d1,d2]; omega) parity (d2 ▸ er) (by exact_mod_cast ha : 0<(p.α:ℝ))
    (by exact_mod_cast cap) (half_pos pos)
  obtain ⟨C,cp,physical⟩ := physical_box_control p hm ha
  refine ⟨(ρ:ℝ)/2/C^(r+2*E),by positivity,C*B,mul_pos cp bp,?_⟩
  intro x y t far
  let Y := point x y p.Y
  let z := 1+(p.α:ℝ)*x
  let b := boxSize x Y
  let R := radial x Y
  have reg : B≤b := le_of_mul_le_mul_left (far.trans (physical x y)) cp
  have small := out x Y reg 1 t (by nlinarith [sq_nonneg t])
  change 0<form (point z Y (V 0)+(ρ:ℝ)/2*R^(D 0/2)) (point z Y (V 1))
    (point z Y (V 2)+(ρ:ℝ)/2*R^(D 2/2)) 1 t at small
  have zval : point x y p.z=z := by simp [z,point_z,coordZ]
  have eval (i : Fin 3) : point x y (U i)=blockValue p.m r E 2 ρ N V i x z Y := by
    rw [point_extended,zval]
  have base : (ρ:ℝ)/2*b^(D 0)≤atInput x y t (quadraticFamily U) := by
    rw [read_quadratic,eval,eval,eval]
    have lead := mul_le_mul_of_nonneg_left (box_radial x Y parity) (half_pos pos).le
    have last : 0≤(ρ:ℝ)*R^(D 2/2)*t^2 := by dsimp [R,radial]; positivity
    have gap : 0≤(N:ℝ)*(Y-z^p.m)^2 := by positivity
    have middle := mul_nonneg gap (sq_nonneg t)
    dsimp only [form] at small
    change (ρ:ℝ)/2*b^(D 0)≤((point z Y (V 0)+(ρ:ℝ)*R^(D 0/2)+(N:ℝ)*(Y-z^p.m)^2)*1^2+
      point z Y (V 1)*1*t+(point z Y (V 2)+(ρ:ℝ)*R^(D 2/2)+(N:ℝ)*(Y-z^p.m)^2)*t^2)
    linarith only [small,lead,last,gap,middle]
  have chord := ChordKernel.chordSpeed_lower ξ ℓ x t
  have ext : atInput x y t (quadraticFamily U)≤atInput x y t S := by
    dsimp only [S]
    rw [eval_extend]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (zero_le_one.trans chord))
  apply le_trans _ (base.trans ext)
  rw [d0,div_mul_eq_mul_div,div_le_iff₀ (pow_pos cp _)]
  have factor := pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..) : 0≤boxSize x y) (physical x y) (r+2*E)
  rw [mul_pow] at factor
  change _≤(ρ:ℝ)/2*b^(r+2*E)*C^(r+2*E)
  linarith only [mul_le_mul_of_nonneg_left factor (half_pos pos).le]

end Waterdrop.Lens.SpeedBarrier
