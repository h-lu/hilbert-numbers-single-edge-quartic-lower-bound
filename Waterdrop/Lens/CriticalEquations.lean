module

public import Waterdrop.Lens.BottomTangent
public import Waterdrop.Lens.CriticalLevels

@[expose] public section

/-! The two exact Cartesian partials of the physical Hamiltonian at
every real point, including points outside the chosen graph lens. -/

noncomputable section
namespace Waterdrop.Lens
open MvPolynomial Hilbert16Target

theorem Parameters.scaled_partials (p : Parameters) (w : Plane) (nonzero : p.β≠0) :
    let z := atPoint p.z w
    let Y := atPoint p.Y w
    let L := atPoint (p.line p.m) w
    let J := atPoint (p.line (p.m*p.d)) w
    let P := Y+(p.θ:ℝ)*Y^p.d
    let G := z^p.m+(p.θ:ℝ)*J
    let dP := ordinateSlope p.d p.θ Y
    let dG := spatialSlope p.m p.d p.α p.θ z
    (p.β:ℝ)*atPoint (pderiv 0 p.H) w=(p.α:ℝ)*w 1*(dG-(slope p.α p.m:ℝ)*dP) ∧
      (p.β:ℝ)*atPoint (pderiv 1 p.H) w=G-P-(Y-L)*dP := by
  have nz : (p.β:ℝ)≠0 := by exact_mod_cast nonzero
  dsimp only
  constructor <;>
    simp [Parameters.H,Parameters.Δ,Parameters.Y,Parameters.line,Parameters.z,atPoint,toReal,ordinateSlope,
      spatialSlope,pderiv_X] <;> field_simp [nz] <;> ring

theorem Parameters.secant_coordinates (p : Parameters) (w : Plane) :
    atPoint p.z w=1+(p.α:ℝ)*w 0 ∧
    atPoint p.Y w=atPoint (p.line p.m) w+(p.β:ℝ)*w 1 ∧
    ∀ k, atPoint (p.line k) w=((1-(p.α:ℝ))^k-(slope p.α k:ℝ)*(1-(p.α:ℝ)))+(slope p.α k:ℝ)*atPoint p.z w := by
  refine ⟨by simp [Parameters.z,atPoint,toReal],by simp [Parameters.Y,atPoint,toReal],?_⟩
  intro k
  simp [Parameters.line,atPoint,toReal]
  ring

/-- The chord and off-chord alternatives of (E.2) in affine physical
coordinates. This equivalence uses the two polynomial partials everywhere. -/
theorem Parameters.critical_equations (p : Parameters) (w : Plane) (ha : p.α≠0) (hb : p.β≠0) :
    let z := atPoint p.z w
    let Y := atPoint p.Y w
    let L := atPoint (p.line p.m) w
    let P := Y+(p.θ:ℝ)*Y^p.d
    let G := z^p.m+(p.θ:ℝ)*atPoint (p.line (p.m*p.d)) w
    let dP := ordinateSlope p.d p.θ Y
    let dG := spatialSlope p.m p.d p.α p.θ z
    Critical p.H w ↔ (Y=L ∧ P=G) ∨ (dG=(slope p.α p.m:ℝ)*dP ∧ G-P=(Y-L)*dP) := by
  intro z Y L P G dP dG
  have ar : (p.α:ℝ)≠0 := by exact_mod_cast ha
  have br : (p.β:ℝ)≠0 := by exact_mod_cast hb
  obtain ⟨hx,hy⟩ := p.scaled_partials w hb
  change (p.β:ℝ)*atPoint (pderiv 0 p.H) w=(p.α:ℝ)*w 1*(dG-(slope p.α p.m:ℝ)*dP) at hx
  change (p.β:ℝ)*atPoint (pderiv 1 p.H) w=G-P-(Y-L)*dP at hy
  have y : Y=L+(p.β:ℝ)*w 1 := (p.secant_coordinates w).2.1
  have critical (a : (p.α:ℝ)*w 1*(dG-(slope p.α p.m:ℝ)*dP)=0) (b : G-P-(Y-L)*dP=0) :
      Critical p.H w := ⟨(mul_eq_zero.mp (hx.trans a)).resolve_left br,(mul_eq_zero.mp (hy.trans b)).resolve_left br⟩
  constructor
  · rintro ⟨x0,y0⟩
    rw [x0,mul_zero] at hx
    rw [y0,mul_zero] at hy
    by_cases chord : w 1=0
    · have same : Y=L := by simpa only [chord,mul_zero,add_zero] using y
      exact Or.inl ⟨same,by rw [same,sub_self,zero_mul,sub_zero] at hy; linarith only [hy]⟩
    · exact Or.inr ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_left (mul_ne_zero ar chord)),
        by linarith only [hy]⟩
  · rintro (⟨line,gap⟩|⟨slope,rate⟩)
    · have wy : w 1=0 := (mul_eq_zero.mp (by linarith only [line,y] : (p.β:ℝ)*w 1=0)).resolve_left br
      exact critical (by rw [wy,mul_zero,zero_mul]) (by rw [line,gap]; ring)
    · exact critical (by rw [slope,sub_self,mul_zero]) (sub_eq_zero.mpr rate)

end Waterdrop.Lens
