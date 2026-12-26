module

public import Waterdrop.Lens.AngularSeparation
public import Waterdrop.Lens.CriticalEquations

@[expose] public section

/-! The angular margin for the two actual polynomial derivatives in
physical coordinates, uniformly at every point outside one box. -/

noncomputable section
namespace Waterdrop.Lens
open Hilbert16Target PlaneCurvature SpeedBarrier MvPolynomial

def Parameters.secantModel (p : Parameters) : SecantModel :=
  let offset := fun k => (1-(p.α:ℝ))^k-(slope p.α k:ℝ)*(1-p.α)
  ⟨p.m-2,p.α,p.β,p.θ,offset p.m,slope p.α p.m,offset (p.m*p.d),slope p.α (p.m*p.d)⟩

theorem Parameters.model_gradient (p : Parameters) (hm : 2≤p.m) (hd : p.d=p.m-1) (ha : 0<p.α) (w : Space) :
    p.secantModel.gradient 1 (w 0,w 1)=
      ((p.β:ℝ)*atPoint (pderiv 1 p.H) w,(p.β:ℝ)*atPoint (pderiv 0 p.H) w) := by
  have β : (p.β:ℝ)=scaleY p.m p.α := by simp [Parameters.β,scaleY]
  have nz : p.β≠0 := by exact_mod_cast (β.trans_ne (scaleY_pos hm ha).ne')
  obtain ⟨hx,hy⟩ := p.scaled_partials w nz
  obtain ⟨z,y,line⟩ := p.secant_coordinates w
  let P := p.secantModel
  have Z : P.Z 1 (w 0)=atPoint p.z w := z.symm
  have L : P.L 1 (w 0)=atPoint (p.line p.m) w := by
    unfold SecantModel.L
    rw [Z,mul_one]
    exact (line p.m).symm
  have J : P.J 1 (w 0)=atPoint (p.line (p.m*p.d)) w := by
    unfold SecantModel.J
    rw [Z,mul_one]
    exact (line (p.m*p.d)).symm
  have Y : P.Y 1 (w 0) (w 1)=atPoint p.Y w := by
    rw [SecantModel.Y,L]
    exact y.symm
  have n : P.n=p.m-2 := rfl
  have m : P.n+2=p.m := by omega
  have d : P.n+1=p.d := by omega
  have dc : (P.n:ℝ)+1=p.d := by exact_mod_cast d
  have mc : (P.n:ℝ)+2=p.m := by exact_mod_cast m
  change P.gradient 1 (w 0,w 1)=_
  have coord : atPoint p.Y w-atPoint (p.line p.m) w=(p.β:ℝ)*w 1 := by linarith only [y]
  have one : p.d-1=P.n := by omega
  have a' : P.α=(p.α:ℝ) := rfl
  have b' : P.β=(p.β:ℝ) := rfl
  have t' : P.θ=(p.θ:ℝ) := rfl
  have l' : P.l=(slope p.α p.m:ℝ) := rfl
  have j' : P.j=(slope p.α (p.m*p.d):ℝ) := rfl
  rw [hy,hx]
  simp only [SecantModel.gradient,Z,Y,J,m,d,dc,mc,one_pow,mul_one,spatialSlope,ordinateSlope,
    one,hd.symm,coord,a',b',t',l',j']


theorem Parameters.power_direction_gap (p : Parameters) (hm : 2≤p.m) (ev : Even p.m) (hd : p.d=p.m-1)
    (ha : 0<p.α) (ht : 0≤p.θ) {a : ℕ} (odd : Odd a) :
    ∃ c>0, ∃ B>0, ∀ w : Space, B≤boxSize (w 0) (w 1) → ∀ t≥0,
      let R := boxSize (w 0) (w 1)
      c ≤ max |t*atPoint (pderiv 1 p.H) w-(w 1/R)^a| |t*atPoint (pderiv 0 p.H) w+(w 0/R)^a| := by
  let P := p.secantModel
  obtain ⟨k,eq⟩ := ev
  have parity : Even P.n := ⟨k-1,by change p.m-2=_; omega⟩
  have bp : 0<(p.β:ℝ) := by simpa [Parameters.β,scaleY] using scaleY_pos hm ha
  obtain ⟨c,cp,B,bp',keep⟩ := P.angular_separation parity (by exact_mod_cast ha : 0<(p.α:ℝ)) bp
    (by exact_mod_cast ht : 0≤(p.θ:ℝ)) odd
  refine ⟨c,cp,B,bp',?_⟩
  intro w far t nonneg R
  have h := keep (w 0) (w 1) far (t/(p.β:ℝ)) (div_nonneg nonneg bp.le)
  dsimp only at h
  rw [p.model_gradient hm hd ha w] at h
  simpa only [← mul_assoc,div_mul_cancel₀ _ bp.ne'] using h

end Waterdrop.Lens
