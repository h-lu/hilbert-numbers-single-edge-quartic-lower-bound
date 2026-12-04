module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! Uniform confinement for the secant critical equations of Appendix E.2.
Here the two powers are n+2 and n+1, with n even. The secant slopes and
intercepts are fixed while the deformation runs through [0,1]. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.SecantCritical
open Set

def Stationary (n : ℕ) (v l u j θ z y : ℝ) : Prop :=
  let L := v+l*z
  let P := y+θ*y^(n+1)
  let dP := 1+θ*(n+1)*y^n
  let G := z^(n+2)+θ*(u+j*z)
  let dG := (n+2)*z^(n+1)+θ*j
  (y=L ∧ P=G) ∨ (dG=l*dP ∧ G-P=(y-L)*dP)

private theorem affine_bound (v l z : ℝ) {w : ℝ} (one : 1≤w) (size : |z|≤w) :
    |v+l*z|≤(|v|+|l|)*w := by
  have c := mul_le_mul_of_nonneg_left one (abs_nonneg v)
  have s := mul_le_mul_of_nonneg_left size (abs_nonneg l)
  calc
    _ ≤ |v|+|l*z| := abs_add_le ..
    _ ≤ _ := by rw [abs_mul]; linarith only [c,s]

/-- The critical equations give a linear bound on the ordinate with a
constant independent of the deformation and of the spatial point. -/
theorem ordinate_bound (n : ℕ) (even : Even n) (v l u j : ℝ) :
    ∃ C>0, ∀ θ∈Icc (0:ℝ) 1, ∀ z y, Stationary n v l u j θ z y → |y|≤C*max 1 |z| := by
  let m : ℝ := n+2
  have mp : 0<m := by dsimp [m]; positivity
  let A := |v|+|l+l/m|
  let B := |u|+|j-j/m|
  let C := 1+(|v|+|l|)+A+B
  have anon : 0≤A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have bnon : 0≤B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro θ ht z y critical
  let w := max 1 |z|
  have one : 1≤w := le_max_left ..
  have size : |z|≤w := le_max_right ..
  have wp : 0≤w := zero_le_one.trans one
  let dP : ℝ := 1+θ*((n:ℝ)+1)*y^n
  have non : 0≤θ*y^n := mul_nonneg ht.1 (even.pow_nonneg y)
  have dp : 1≤dP := by
    dsimp [dP]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg ht.1 (by positivity)) (even.pow_nonneg y))
  rcases critical with ⟨line,_⟩ | ⟨spatial,vertical⟩
  · rw [line]
    apply (affine_bound v l z one size).trans
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [anon,bnon]) wp
  · change m*z^(n+1)+θ*j=l*dP at spatial
    change z^(n+2)+θ*(u+j*z)-(y+θ*y^(n+1))=(y-(v+l*z))*dP at vertical
    have iden : y*(1+θ*y^n+dP)=(v+(l+l/m)*z)*dP+θ*(u+(j-j/m)*z) := by
      field_simp [mp.ne']
      rw [show z^(n+2)=z^(n+1)*z from pow_succ ..,pow_succ y n] at vertical
      linear_combination z*spatial - m*vertical
    have h1 := affine_bound v (l+l/m) z one size
    have h2 := affine_bound u (j-j/m) z one size
    have θb : |θ*(u+(j-j/m)*z)|≤B*w := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h2
    have total : |y| * dP≤(A+B)*w*dP := calc
      _ ≤ |y*(1+θ*y^n+dP)| := by
        rw [abs_mul,abs_of_nonneg (show 0≤1+θ*y^n+dP by linarith only [non,dp])]
        exact mul_le_mul_of_nonneg_left (by linarith only [non]) (abs_nonneg y)
      _ = _ := congrArg abs iden
      _ ≤ |(v+(l+l/m)*z)*dP|+|θ*(u+(j-j/m)*z)| := abs_add_le ..
      _ ≤ _ := by
        rw [abs_mul,abs_of_nonneg (zero_le_one.trans dp)]
        have first := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans dp)
        have second := mul_le_mul_of_nonneg_left dp (mul_nonneg bnon wp)
        change |v+(l+l/m)*z| * dP≤A*w*dP at first
        linarith only [first,θb,second]
    have small := (le_of_mul_le_mul_right total (zero_lt_one.trans_le dp))
    exact small.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [abs_nonneg v,abs_nonneg l]) wp)

/-- One bounded box works for all real solutions of both critical systems
and every deformation 0 ≤ θ ≤ 1. -/
theorem uniform_coordinates (n : ℕ) (even : Even n) (v l u j : ℝ) :
    ∃ R>0, ∀ θ∈Icc (0:ℝ) 1, ∀ z y, Stationary n v l u j θ z y → |z|≤R ∧ |y|≤R := by
  obtain ⟨C,cp,control⟩ := ordinate_bound n even v l u j
  let chord := C+C^(n+1)+|u|+|j|
  let other := |l| * (1+((n:ℝ)+1)*C^n)+|j|
  let Z := max 1 (max chord other)
  have oneZ : 1≤Z := le_max_left ..
  have zbound (θ) (ht : θ∈Icc (0:ℝ) 1) (z y) (crit : Stationary n v l u j θ z y) : |z|≤Z := by
    by_cases lo : 1≤|z|
    · let w := |z|
      have wp : 0<w := zero_lt_one.trans_le lo
      have hY : |y|≤C*w := by simpa only [w,max_eq_right lo] using control θ ht z y crit
      have mulθ (x : ℝ) : |θ*x|≤|x| := by
        rw [abs_mul,abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2
      have wle : w≤w^(n+1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_left wp.le (one_le_pow₀ lo)
      rcases crit with ⟨_,eqn⟩ | ⟨eqn,_⟩
      · have eq : z^(n+2)=y+θ*y^(n+1)-θ*(u+j*z) := by linarith only [eqn]
        have raw : w^(n+2)≤|y|+|y|^(n+1)+(|u|+|j|)*w := calc
          _ = |z^(n+2)| := (abs_pow ..).symm
          _ = _ := congrArg abs eq
          _ ≤ |y+θ*y^(n+1)|+|θ*(u+j*z)| := abs_sub ..
          _ ≤ _ := by
            have h := (abs_add_le y (θ*y^(n+1))).trans (add_le_add le_rfl (mulθ _))
            rw [abs_pow] at h
            exact add_le_add h ((mulθ _).trans (affine_bound u j z lo le_rfl))
        have yp := pow_le_pow_left₀ (abs_nonneg y) hY (n+1)
        rw [mul_pow] at yp
        have cw := mul_le_mul_of_nonneg_left wle cp.le
        have jw := mul_le_mul_of_nonneg_left wle (add_nonneg (abs_nonneg u) (abs_nonneg j))
        rw [pow_succ w (n+1)] at raw
        have bound : w^(n+1)*w≤w^(n+1)*chord := by
          dsimp [chord]
          linarith only [raw,yp,hY,cw,jw]
        exact (le_of_mul_le_mul_left bound (pow_pos wp _)).trans ((le_max_left ..).trans (le_max_right ..))
      · have eq : ((n:ℝ)+2)*z^(n+1)=l*(1+θ*((n:ℝ)+1)*y^n)-θ*j := by linarith only [eqn]
        have ypow := pow_le_pow_left₀ (abs_nonneg y) hY n
        rw [mul_pow] at ypow
        have dy : |1+θ*((n:ℝ)+1)*y^n|≤1+((n:ℝ)+1)*|y|^n := by
          have h := abs_add_le (1:ℝ) (θ*((n:ℝ)+1)*y^n)
          rw [abs_one,abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1),abs_pow] at h
          have cut := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity : 0≤(n:ℝ)+1) ht.2)
            (pow_nonneg (abs_nonneg y) n)
          linarith only [h,cut]
        have first := abs_sub (l*(1+θ*((n:ℝ)+1)*y^n)) (θ*j)
        rw [← eq,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+2),abs_pow,abs_mul] at first
        have h := first.trans (add_le_add (mul_le_mul_of_nonneg_left dy (abs_nonneg l)) (mulθ j))
        have base : 1≤w^n := one_le_pow₀ lo
        have dd := mul_le_mul_of_nonneg_left ypow (by positivity : 0≤(n:ℝ)+1)
        have weight := mul_le_mul_of_nonneg_left (add_le_add base dd) (abs_nonneg l)
        have jbound := mul_le_mul_of_nonneg_left base (abs_nonneg j)
        have mpos : 1≤(n:ℝ)+2 := by linarith only [Nat.cast_nonneg (α:=ℝ) n]
        have prod := le_mul_of_one_le_left (pow_nonneg wp.le (n+1)) mpos
        have bound : w^n*w≤w^n*other := by
          rw [←pow_succ]
          change ((n:ℝ)+2)*w^(n+1)≤_ at h
          dsimp [other]
          linarith only [prod,h,weight,jbound]
        exact (le_of_mul_le_mul_left bound (pow_pos wp _)).trans ((le_max_right ..).trans (le_max_right ..))
    · exact (le_of_not_ge lo).trans oneZ
  refine ⟨max Z (C*Z),lt_of_lt_of_le (zero_lt_one.trans_le oneZ) (le_max_left ..),?_⟩
  intro θ ht z y crit
  have zx := zbound θ ht z y crit
  exact ⟨zx.trans (le_max_left ..),(control θ ht z y crit).trans
    ((mul_le_mul_of_nonneg_left (max_le oneZ zx) cp.le).trans (le_max_right ..))⟩

end Waterdrop.Lens.SecantCritical
