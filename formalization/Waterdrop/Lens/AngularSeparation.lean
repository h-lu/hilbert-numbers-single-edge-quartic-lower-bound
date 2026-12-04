module

public import Waterdrop.Lens.VerticalDirections

/-! One angular margin at infinity for the actual secant Hamiltonian
against an odd power correction, with a free nonnegative multiplier. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.SecantModel
open ExteriorDirections SpeedBarrier Set

theorem angular_separation (p : SecantModel) (even : Even p.n) (ap : 0<p.α) (bp : 0<p.β) (tp : 0≤p.θ)
    {a : ℕ} (odd : Odd a) :
    ∃ c>0, ∃ B>0, ∀ x y : ℝ, B≤boxSize x y → ∀ t≥0,
      let R := boxSize x y
      let H := p.gradient 1 (x,y)
      c≤max |t*H.1-(y/R)^a| |t*H.2+(x/R)^a| := by
  obtain ⟨F,fp,M,mp,vertical⟩ := p.vertical_control even ap bp tp
  let δ := min (1/2:ℝ) (1/(2*F*p.α))
  have dp : 0<δ := lt_min (by norm_num) (by positivity)
  let K := {w : Pair | |w.1|≤1 ∧ |w.2|≤1 ∧ δ≤|w.1|}
  have transverse (w : Pair) (hw : w∈K) :
      (p.gradient 0 w).1*w.1^a+(p.gradient 0 w).2*w.2^a≠0 :=
    p.transverse_top odd ap (abs_pos.mp (dp.trans_le hw.2.2)) _
  obtain ⟨η,ep,away⟩ := compact_margin (unit_cone_compact δ) a p.gradient p.continuous_gradient transverse
  let B := max (max (2*F) M) (max 2 (2/η))
  refine ⟨min η (1/4),lt_min ep (by norm_num),B,(mp.trans_le (le_max_right ..)).trans_le (le_max_left ..),?_⟩
  intro x y large t nonneg R H
  have r₂ : 2≤R := ((le_max_left ..).trans (le_max_right ..)).trans large
  have rp : 0<R := by linarith
  have rx : |x|≤R := (le_max_left ..).trans (le_max_right ..)
  have ry : |y|≤R := (le_max_right ..).trans (le_max_right ..)
  let X := x/R
  let Y := y/R
  have xn : |X|=|x|/R := by rw [abs_div,abs_of_pos rp]
  have yn : |Y|=|y|/R := by rw [abs_div,abs_of_pos rp]
  by_cases cone : δ≤|X|
  · have absu : |R⁻¹|<η := by
      have er : 2/η≤R := ((le_max_right ..).trans (le_max_right ..)).trans large
      rw [abs_of_pos (inv_pos.mpr rp),inv_eq_one_div,div_lt_iff₀ rp]
      linarith only [(div_le_iff₀ ep).mp er]
    have loc : (X,Y)∈K := ⟨xn ▸ (div_le_one rp).mpr rx,yn ▸ (div_le_one rp).mpr ry,cone⟩
    have scale := p.gradient_scale R⁻¹ 1 x y
    change p.gradient (R⁻¹*1) (R⁻¹*x,R⁻¹*y)=_ at scale
    rw [mul_one,show R⁻¹*x=X by dsimp [X]; ring,show R⁻¹*y=Y by dsimp [Y]; ring] at scale
    have eq : t*R^(p.n+2)*(R⁻¹)^(p.n+2)=t := by rw [inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ rp.ne'),mul_one]
    have keep := away _ absu (X,Y) loc (t*R^(p.n+2))
    rw [scale] at keep
    simpa only [← mul_assoc,eq] using (min_le_left η (1/4:ℝ)).trans keep
  · have thin : |X|≤1/2 := (le_of_not_ge cone).trans (min_le_left ..)
    have xs : |x|<R := by
      rw [xn] at thin
      linarith only [(div_le_iff₀ rp).mp thin,rp]
    have yr : |y|=R := by
      apply le_antisymm ry
      by_contra! h
      exact (show R<R from max_lt (by linarith : (1:ℝ)<R) (max_lt xs h)).false
    have unit : |Y|=1 := by rw [yn,yr,div_self rp.ne']
    have fbound : 2*F≤R := ((le_max_left ..).trans (le_max_left ..)).trans large
    have mbound : M≤|y| := yr ▸ ((le_max_right ..).trans (le_max_left ..)).trans large
    have comp : |x|≤R/(2*F*p.α) := by
      have h := (le_of_not_ge cone).trans (min_le_right ..)
      rw [xn,div_le_div_iff₀ rp (by positivity)] at h
      rw [le_div_iff₀ (by positivity)]
      linarith only [h]
    have b : F*max 1 |p.Z 1 x|≤|y| := by
      rw [yr,mul_max_of_nonneg _ _ fp.le]
      apply max_le (by linarith only [fbound,rp])
      have zz : |p.Z 1 x|≤1+p.α*|x| := by simpa [Z,abs_mul,abs_of_pos ap] using abs_add_le (1:ℝ) (p.α*x)
      apply (mul_le_mul_of_nonneg_left zz fp.le).trans
      linarith only [(le_div_iff₀ (by positivity)).mp comp,fbound]
    obtain ⟨neg,pos⟩ := vertical x y b mbound
    have e := vertical_margin (A:=H.1) (B:=H.2) odd thin unit nonneg
      (fun h => neg (by simpa using (div_lt_iff₀ rp).mp h))
      (fun h => pos ((div_pos_iff_of_pos_right rp).mp h))
    exact (min_le_right ..).trans e

end Waterdrop.Lens.SecantModel
