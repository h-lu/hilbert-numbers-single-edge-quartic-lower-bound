module

public import Waterdrop.Lens.PlaneCriticalConfinement
public import Waterdrop.Analysis.FixedRoots

@[expose] public section

/-! The two alternatives of (E.2) as functions of a real deformation
parameter. At zero the off-chord equations select one interior point. -/

noncomputable section
namespace Waterdrop.Lens
open Set Filter Polynomial Hilbert16Target PlaneCurvature
open scoped Topology Polynomial

def chordBase (m : ℕ) (α : ℚ) : ℝ[X] := (coordZ α)^m-linePoly α m

def chordChange (m d : ℕ) (α : ℚ) : ℝ[X] := linePoly α (m*d)-(linePoly α m)^d

theorem chordBase_derivative (m : ℕ) (α : ℚ) (x : ℝ) :
    (chordBase m α).derivative.eval x=(α:ℝ)*((m:ℝ)*((coordZ α).eval x)^(m-1)-(slope α m:ℝ)) := by
  simp [chordBase,linePoly,coordZ,derivative_pow]
  ring

theorem chord_reference {m : ℕ} (hm : 2 ≤ m) (ev : Even m) {α : ℚ} (ha : 0<α) :
    ∃ h∈Ioo (-1:ℝ) 1, (chordBase m α).eval h<0 ∧
      (∀ x, (chordBase m α).derivative.eval x=0 ↔ x=h) ∧
      ∀ x, (chordBase m α).eval x=0 ↔ x= -1 ∨ x=1 := by
  have ap : 0<(α:ℝ) := by exact_mod_cast ha
  have mp : 0<(m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have odd : Odd (m-1) := Nat.Even.sub_odd (by omega) ev (by decide : Odd 1)
  have mono : StrictMono (chordBase m α).derivative.eval := by
    intro a b ab
    change (chordBase m α).derivative.eval a < (chordBase m α).derivative.eval b
    rw [chordBase_derivative,chordBase_derivative]
    apply mul_lt_mul_of_pos_left _ ap
    apply sub_lt_sub_right
    apply mul_lt_mul_of_pos_left _ mp
    apply odd.strictMono_pow
    simpa [coordZ,ap] using mul_lt_mul_of_pos_left ab ap
  have ends (x : ℚ) (hx : x= -1 ∨ x=1) : (chordBase m α).eval (x:ℝ)=0 := by
    simp [chordBase,line_end ha.ne' m hx]
  obtain ⟨h,mem,_,neg,crit,roots⟩ := FixedRoots.two_roots (by norm_num : (-1:ℝ)<1)
    ⟨by simpa using ends (-1) (.inl rfl),by simpa using ends 1 (.inr rfl)⟩ mono
  exact ⟨h,mem,neg,crit,roots⟩

def offChord (m d : ℕ) (α : ℚ) (θ : ℝ) (w : Space) : ℝ×ℝ :=
  let z := (coordZ α).eval (w 0)
  let L := (linePoly α m).eval (w 0)
  let y := L+scaleY m α*w 1
  let dp := ordinateSlope d θ y
  (spatialSlope m d α θ z-(slope α m:ℝ)*dp,
   z^m+θ*(linePoly α (m*d)).eval (w 0)-(y+θ*y^d)-scaleY m α*w 1*dp)

theorem continuous_offChord (m d : ℕ) (α : ℚ) :
    Continuous (fun u : ℝ×Space => offChord m d α u.1 u.2) := by
  dsimp [offChord,ordinateSlope,spatialSlope]
  fun_prop

theorem Parameters.stationary_coordinates (p : Parameters) {w : Space} (ha : 0<p.α) (hm : 2≤p.m) :
    Critical p.H w ↔
      (w 1=0 ∧ (chordBase p.m p.α).eval (w 0)+(p.θ:ℝ)*(chordChange p.m p.d p.α).eval (w 0)=0) ∨
      offChord p.m p.d p.α p.θ w=0 := by
  have β : (p.β:ℝ)=scaleY p.m p.α := by simp [Parameters.β,scaleY]
  have nz := (scaleY_pos hm ha).ne'
  have nb : p.β≠0 := by exact_mod_cast (β.trans_ne nz)
  have Z : atPoint p.z w=(coordZ p.α).eval (w 0) := by simp [Parameters.z,atPoint,toReal,coordZ]
  have L (j) : atPoint (p.line j) w=(linePoly p.α j).eval (w 0) := by
    simp [Parameters.line,Parameters.z,atPoint,toReal,linePoly,coordZ]
  have Y := (p.secant_coordinates w).2.1
  rw [L,β] at Y
  have alternatives := p.critical_equations w ha.ne' nb
  dsimp only at alternatives
  rw [alternatives]
  simp only [Z,Y,L,offChord,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,chordBase,chordChange,
    eval_sub,eval_pow]
  constructor
  · rintro (⟨eq1,eq2⟩|⟨eq1,eq2⟩)
    · have y0 : w 1=0 := (mul_eq_zero.mp (by linarith only [eq1] : scaleY p.m p.α*w 1=0)).resolve_left nz
      exact Or.inl ⟨y0,by rw [y0,mul_zero,add_zero] at eq2; linarith only [eq2]⟩
    · refine Or.inr ⟨sub_eq_zero.mpr eq1,?_⟩
      linear_combination eq2
  · rintro (⟨y0,eq⟩|⟨eq1,eq2⟩)
    · left
      rw [y0,mul_zero,add_zero]
      exact ⟨rfl,by linarith only [eq]⟩
    · right
      exact ⟨sub_eq_zero.mp eq1,by linear_combination eq2⟩

theorem offChord_zero_mem {m : ℕ} (hm : 2 ≤ m) (ev : Even m) (d : ℕ) {α : ℚ} (ha : 0<α)
    {w : Space} (eq : offChord m d α 0 w=0) : w∈lensSet (bottomGraph m d α 0) := by
  obtain ⟨h,inside,negative,critical,_⟩ := chord_reference hm ev ha
  have slopeEq := congrArg Prod.fst eq
  have gapEq := congrArg Prod.snd eq
  simp only [offChord,ordinateSlope,spatialSlope,zero_mul,add_zero,mul_one,Prod.fst_zero,
    Prod.snd_zero] at slopeEq gapEq
  have x : w 0=h := (critical _).mp (by rw [chordBase_derivative,slopeEq,mul_zero])
  have mid : (baseGraph m α).eval (w 0)=2*w 1 := by
    simp only [baseGraph,eval_mul,eval_C,eval_sub,eval_pow]
    rw [inv_mul_eq_iff_eq_mul₀ (scaleY_pos hm ha).ne']
    linarith only [gapEq]
  have neg : (baseGraph m α).eval (w 0)<0 := by
    change (C (scaleY m α)⁻¹*chordBase m α).eval (w 0)<0
    rw [eval_mul,eval_C,x]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (scaleY_pos hm ha)) negative
  rw [bottomGraph_zero]
  exact ⟨x ▸ inside,by linarith,by linarith⟩

end Waterdrop.Lens
