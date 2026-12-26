module

public import Waterdrop.Lens.CriticalEquations
public import Waterdrop.Lens.SecantCriticalBounds

@[expose] public section

/-! No physical Hamiltonian critical point can escape to infinity as the
plane-class deformation tends to zero. The compact set is chosen before θ. -/

noncomputable section
namespace Waterdrop.Lens
open Set Hilbert16Target PlaneCurvature

private def lineOffset (α : ℚ) (k : ℕ) : ℝ := (1-(α:ℝ))^k-(slope α k:ℝ)*(1-(α:ℝ))

private theorem compact_coordinates (n : ℕ) (even : Even n) {α : ℚ} (ha : 0<α) :
    ∃ K : Set Space, IsCompact K ∧ ∀ θ∈Icc (0:ℚ) 1, ∀ w,
      Critical (Parameters.mk (n+2) (n+1) α θ).H w → w∈K := by
  let v := lineOffset α (n+2)
  let l : ℝ := slope α (n+2)
  let u := lineOffset α ((n+2)*(n+1))
  let j : ℝ := slope α ((n+2)*(n+1))
  let β := scaleY (n+2) α
  have br : 0<β := scaleY_pos (by omega) ha
  have ar : 0<(α:ℝ) := by exact_mod_cast ha
  obtain ⟨R,_,bound⟩ := SecantCritical.uniform_coordinates n even v l u j
  let X := (R+1)/(α:ℝ)
  let Y := (R+|v|+|l| * R)/β
  refine ⟨Icc ![-X,-Y] ![X,Y],isCompact_Icc,?_⟩
  intro θ hθ w crit
  let p := Parameters.mk (n+2) (n+1) α θ
  let Z := atPoint p.z w
  let V := atPoint p.Y w
  have beta : (p.β:ℝ)=β := by simp [p,Parameters.β,β,scaleY]
  have bp : 0<(p.β:ℝ) := beta ▸ br
  have bq : p.β≠0 := by exact_mod_cast bp.ne'
  have co := p.secant_coordinates w
  have L : atPoint (p.line p.m) w=v+l*Z := co.2.2 _
  have J : atPoint (p.line (p.m*p.d)) w=u+j*Z := co.2.2 _
  have equations := (p.critical_equations w ha.ne' bq).mp crit
  have stationary : SecantCritical.Stationary n v l u j θ Z V := by
    simp only [L,J,ordinateSlope,spatialSlope] at equations
    simpa only [SecantCritical.Stationary,p,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.add_sub_cancel,
      show n+2-1=n+1 by omega] using equations
  have interval : (θ:ℝ)∈Icc (0:ℝ) 1 := ⟨by exact_mod_cast hθ.1,by exact_mod_cast hθ.2⟩
  obtain ⟨zR,vR⟩ := bound (θ:ℝ) interval Z V stationary
  have zx : (α:ℝ)*w 0=Z-1 := by linarith only [show Z=1+(α:ℝ)*w 0 from co.1]
  have vy : β*w 1=V-(v+l*Z) := by
    have eq : V=atPoint (p.line p.m) w+(p.β:ℝ)*w 1 := co.2.1
    rw [L,beta] at eq
    linarith only [eq]
  have bx : |w 0|≤X := (le_div_iff₀ ar).mpr (calc
    |w 0| * (α:ℝ)=|(α:ℝ)*w 0| := by rw [abs_mul,abs_of_pos ar,mul_comm]
    _ = |Z-1| := congrArg abs zx
    _ ≤ R+1 := by simpa only [abs_one] using (abs_sub Z 1).trans (add_le_add zR (le_refl |(1:ℝ)|)))
  have by' : |w 1|≤Y := (le_div_iff₀ br).mpr (calc
    |w 1| * β=|β*w 1| := by rw [abs_mul,abs_of_pos br,mul_comm]
    _ = |V-(v+l*Z)| := congrArg abs vy
    _ ≤ |V|+|v+l*Z| := abs_sub ..
    _ ≤ R+|v|+|l| * R := by
      have h := abs_add_le v (l*Z)
      rw [abs_mul] at h
      linarith only [h,vR,mul_le_mul_of_nonneg_left zR (abs_nonneg l)])
  obtain ⟨x0,x1⟩ := abs_le.mp bx
  obtain ⟨y0,y1⟩ := abs_le.mp by'
  exact ⟨fun i => by fin_cases i <;> assumption, fun i => by fin_cases i <;> assumption⟩

/-- The actual plane-class energy with d=m-1 has one compact critical-point
bound for the full rational deformation interval [0,1], on and off the chord. -/
theorem plane_critical_compact (m : ℕ) (hm : 2 ≤ m) (even : Even m) {α : ℚ} (ha : 0<α) :
    ∃ K : Set Space, IsCompact K ∧ ∀ θ∈Icc (0:ℚ) 1, ∀ w,
      Critical (Parameters.mk m (m-1) α θ).H w → w∈K := by
  obtain ⟨k,hk⟩ := even
  have parity : Even (m-2) := ⟨k-1,by omega⟩
  simpa only [show m-2+2=m by omega,show m-2+1=m-1 by omega] using compact_coordinates (m-2) parity ha

/-- The same outer compact set works for every globally positive speed
and every numerator on the unperturbed slice of these rational families. -/
theorem plane_drift_compact (m : ℕ) (hm : 2 ≤ m) (even : Even m) {α : ℚ} (ha : 0<α) :
    ∃ K : Set Space, IsCompact K ∧ ∀ θ∈Icc (0:ℚ) 1, ∀ A : Waterdrop.Family,
      A.H=(Parameters.mk m (m-1) α θ).H → (∀ w, 0<atPoint A.S w) → equilibria (A.field 0)⊆K := by
  obtain ⟨K,compact,outer⟩ := plane_critical_compact m hm even ha
  refine ⟨K,compact,?_⟩
  intro θ ht A energy positive w eq
  exact outer θ ht w (energy ▸ (drift_zero_iff (positive w).ne').1 eq)

end Waterdrop.Lens
