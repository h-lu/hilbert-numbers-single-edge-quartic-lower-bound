module

public import Waterdrop.Lens.SecantDirections

/-! Quantitative exclusion of an opposing horizontal gradient in the
vertical directions, including both signs of the ordinate in Appendix E.2. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.SecantModel
open ExteriorDirections Set

theorem vertical_control (p : SecantModel) (even : Even p.n) (ap : 0<p.α) (bp : 0<p.β) (tp : 0≤p.θ) :
    ∃ F>0, ∃ M>0, ∀ x y : ℝ, F*max 1 |p.Z 1 x|≤|y| → M≤|y| →
      (y<0 → 0≤(p.gradient 1 (x,y)).1) ∧
      (0<y → 0<(p.gradient 1 (x,y)).1 → (p.gradient 1 (x,y)).1≤|(p.gradient 1 (x,y)).2|) := by
  let K := |p.v|+|p.l|
  let T := p.θ*(|p.u|+|p.j|)
  let C := 1+T
  let B := 2+|p.θ*p.j|
  let F := max 1 (max ((K+T+2*|p.l| * C)/p.β) (2*C/p.α))
  let M := C*B^(p.n+2)/p.β+1
  have kp : 0≤K := by dsimp [K]; positivity
  have tp' : 0≤T := by dsimp [T]; positivity
  have cp : 0<C := by dsimp [C]; positivity
  have Bp : 1≤B := by dsimp [B]; linarith [abs_nonneg (p.θ*p.j)]
  have C₁ : 0≤2*|p.l| * C := by positivity
  refine ⟨F,zero_lt_one.trans_le (le_max_left ..),M,by dsimp [M,B,C,T]; positivity,?_⟩
  intro x y cone far
  let z := p.Z 1 x
  let b := max 1 |z|
  let V := p.Y 1 x y
  let G := z^(p.n+2)+p.θ*p.J 1 x
  let P := V+p.θ*V^(p.n+1)
  let dG := (p.n+2:ℝ)*z^(p.n+1)+p.θ*p.j
  let dP := 1+p.θ*(p.n+1)*V^p.n
  have form : p.gradient 1 (x,y)=(G-P-p.β*y*dP,p.α*y*(dG-p.l*dP)) := by
    simp [gradient,G,P,dG,dP,z,V]
  rw [form]
  change (y<0 → 0≤G-P-p.β*y*dP) ∧ (0<y → 0<G-P-p.β*y*dP → G-P-p.β*y*dP≤|p.α*y*(dG-p.l*dP)|)
  have one : 1≤b := le_max_left ..
  have bz : |z|≤b := le_max_right ..
  have bn : 0≤b := zero_le_one.trans one
  have bn1 : b≤b^(p.n+1) := by simpa only [pow_one] using pow_le_pow_right₀ one (show 1≤p.n+1 by omega)
  have bm : b≤b^(p.n+2) := by simpa only [pow_one] using pow_le_pow_right₀ one (show 1≤p.n+2 by omega)
  have line (h j : ℝ) : |h+j*z|≤(|h|+|j|)*b := by
    apply (abs_add_le ..).trans
    rw [abs_mul,add_mul]
    exact add_le_add (le_mul_of_one_le_right (abs_nonneg h) one) (mul_le_mul_of_nonneg_left bz (abs_nonneg j))
  have lbound : |p.L 1 x|≤K*b := by simpa [L,K,z] using line p.v p.l
  have jbound : |p.θ*p.J 1 x|≤T*b := by
    rw [abs_mul,abs_of_nonneg tp]
    simpa [J,T,z,mul_assoc] using mul_le_mul_of_nonneg_left (line p.u p.j) tp
  have gLow : -(T*b)≤G := by
    have en : Even (p.n+2) := even.add (by decide : Even 2)
    dsimp [G]; linarith only [(abs_le.mp jbound).1,en.pow_nonneg z]
  have gUp : G≤C*b^(p.n+2) := by
    have pow : z^(p.n+2)≤b^(p.n+2) := (le_abs_self (z^(p.n+2))).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) bz _)
    dsimp [G,C]; linarith only [pow,(abs_le.mp jbound).2,mul_le_mul_of_nonneg_left bm tp']
  have wide : (K+T+2*|p.l| * C)*b≤p.β*|y| := by
    have h := (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..) :
      (K+T+2*|p.l| * C)/p.β≤F) bn).trans cone
    rw [div_mul_eq_mul_div,div_le_iff₀ bp] at h
    linarith only [h]
  have high : 2*C*b≤p.α*|y| := by
    have h := (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..) : 2*C/p.α≤F) bn).trans cone
    rw [div_mul_eq_mul_div,div_le_iff₀ ap] at h
    linarith only [h]
  have dp : 1≤dP := by
    dsimp [dP]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg tp (by positivity)) (even.pow_nonneg V))
  have odd : Odd (p.n+1) := even.add_odd (by decide : Odd 1)
  constructor
  · intro yn
    rw [abs_of_neg yn] at wide
    have vp : V≤0 := by
      dsimp [V,Y]
      linarith only [(abs_le.mp lbound).2,wide,mul_nonneg tp' bn,mul_nonneg C₁ bn]
    have pp : P≤0 := add_nonpos vp (mul_nonpos_of_nonneg_of_nonpos tp (odd.pow_nonpos vp))
    have more := mul_le_mul_of_nonpos_left dp (mul_nonpos_of_nonneg_of_nonpos bp.le yn.le)
    linarith only [more,gLow,pp,wide,mul_nonneg kp bn,mul_nonneg C₁ bn]
  · intro yp positive
    rw [abs_of_pos yp] at wide high far
    have vp : 0≤V := by
      dsimp [V,Y]
      linarith only [(abs_le.mp lbound).1,wide,mul_nonneg tp' bn,mul_nonneg C₁ bn]
    have pp : 0≤P := add_nonneg vp (mul_nonneg tp (pow_nonneg vp _))
    have byp : 0<p.β*y := mul_pos bp yp
    have val : p.β*y*dP≤C*b^(p.n+2) := by linarith only [positive,pp,gUp]
    have large : B<b := by
      by_contra! small
      have f : C*B^(p.n+2)<p.β*y := by
        change C*B^(p.n+2)/p.β+1≤y at far
        have h := (div_lt_iff₀ bp).mp (show C*B^(p.n+2)/p.β<y by linarith only [far])
        linarith only [h]
      linarith only [f,val,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bn small (p.n+2)) cp.le,
        mul_le_mul_of_nonneg_left dp byp.le]
    have zabs : |z|=b := (max_eq_right (le_of_not_ge (fun h : 1≥|z| =>
      (Bp.trans_lt large).ne (max_eq_left h).symm))).symm
    have dgl : b^(p.n+1)≤|dG| := by
      have upper := abs_sub dG (p.θ*p.j)
      rw [show dG-p.θ*p.j=(p.n+2:ℝ)*z^(p.n+1) by dsimp [dG]; ring,abs_mul,abs_pow,zabs,abs_of_pos (by positivity : 0<(p.n+2:ℝ))] at upper
      have jsmall : |p.θ*p.j|≤b^(p.n+1) := by dsimp [B] at large; linarith only [large,bn1]
      have nn : 0≤(p.n:ℝ)*b^(p.n+1) := by positivity
      linarith only [upper,jsmall,nn]
    have lwide : 2*|p.l| * C*b≤p.β*y := by linarith only [wide,mul_nonneg kp bn,mul_nonneg tp' bn]
    have cost : 2*|p.l| * dP≤b^(p.n+1) := by
      apply le_of_mul_le_mul_left (a:=p.β*y) _ byp
      have a := mul_le_mul_of_nonneg_left val (show 0≤2*|p.l| by positivity)
      have h := mul_le_mul_of_nonneg_right lwide (pow_nonneg bn (p.n+1))
      rw [pow_succ b (p.n+1)] at a
      linarith only [a,h]
    have bend : b^(p.n+1)≤2*|dG-p.l*dP| := by
      have h := abs_add_le (dG-p.l*dP) (p.l*dP)
      rw [sub_add_cancel,abs_mul,abs_of_nonneg (zero_le_one.trans dp)] at h
      linarith only [dgl,cost,h]
    rw [abs_mul,abs_of_pos (mul_pos ap yp)]
    rw [pow_succ b (p.n+1)] at gUp
    linarith only [gUp,pp,mul_nonneg byp.le (zero_le_one.trans dp),
      mul_le_mul_of_nonneg_left bend (mul_pos ap yp).le,mul_le_mul_of_nonneg_right high (pow_nonneg bn (p.n+1))]

end Waterdrop.Lens.SecantModel
