module

public import Waterdrop.Lens.PhysicalDirections
public import Waterdrop.Dynamics.DegreeWitness

@[expose] public section

/-! Uniform exclusion of real equilibria at infinity for the selected
raw field plus the exact Appendix E power correction. -/

noncomputable section
namespace Waterdrop
open Set Hilbert16Target MvPolynomial Lens Lens.SpeedBarrier
open Lens.ChordExtension

theorem Family.power_correction_outside (A : Waterdrop.Family) {a : ℕ} {c C B : ℝ}
    (gap : ∀ w : Hilbert16Target.Plane, B≤boxSize (w 0) (w 1) → ∀ t≥0,
      let R := boxSize (w 0) (w 1)
      c ≤ max |t*atPoint (pderiv 1 A.H) w-(w 1/R)^a| |t*atPoint (pderiv 0 A.H) w+(w 0/R)^a|)
    (raw : ∀ w : Hilbert16Target.Plane, B≤boxSize (w 0) (w 1) →
      let M := atPoint A.S w*(boxSize (w 0) (w 1))^a
      0<M ∧ |atPoint A.U w|≤C*M ∧ |atPoint A.V w|≤C*M)
    {k : ℚ} (kp : 0<(k:ℝ)) (large : C<c*k) {ε : ℝ} (ep : 0<ε)
    {w : Hilbert16Target.Plane} (far : B≤boxSize (w 0) (w 1)) :
    w∉equilibria ((A.powerCorrection a k).field ε) := by
  intro zero
  change fieldValue ((A.powerCorrection a k).field ε) w=0 at zero
  let R := boxSize (w 0) (w 1)
  let S := atPoint A.S w
  let U := atPoint A.U w
  let V := atPoint A.V w
  let Hx := atPoint (pderiv 0 A.H) w
  let Hy := atPoint (pderiv 1 A.H) w
  have eq₀ : S*Hy+ε*(U-(k:ℝ)*S*(w 1)^a)=0 := by
    simpa [S,U,Hy,fieldValue,Family.field,Family.drift,Family.perturbation,Family.powerCorrection,atPoint,toReal]
      using congrFun zero 0
  have eq₁ : -(S*Hx)+ε*(V-(k:ℝ)*S*(w 0)^a)=0 := by
    simpa [S,V,Hx,fieldValue,Family.field,Family.drift,Family.perturbation,Family.powerCorrection,atPoint,toReal]
      using congrFun zero 1
  obtain ⟨positive,b₀,b₁⟩ := raw w far
  change 0<S*R^a at positive
  have rp : 0<R := zero_lt_one.trans_le (le_max_left ..)
  have sp : 0<S := pos_of_mul_pos_left positive (pow_nonneg rp.le _)
  let t := 1/(ε*k*R^a)
  have tp : 0<t := by dsimp [t]; positivity
  have t₀ : t*Hy-(w 1/R)^a= -U/((k:ℝ)*(S*R^a)) := by
    dsimp [t]
    rw [div_pow]
    field_simp [rp.ne',kp.ne',sp.ne',ep.ne']
    linear_combination eq₀
  have t₁ : t*Hx+(w 0/R)^a= V/((k:ℝ)*(S*R^a)) := by
    dsimp [t]
    rw [div_pow]
    field_simp [rp.ne',kp.ne',sp.ne',ep.ne']
    linear_combination -eq₁
  have h := gap w far t tp.le
  change c ≤ max |t*Hy-(w 1/R)^a| |t*Hx+(w 0/R)^a| at h
  rw [t₀,t₁,abs_div,abs_neg,abs_div,abs_of_pos (mul_pos kp positive)] at h
  have strict := mul_lt_mul_of_pos_right large positive
  have ub : C*(S*R^a)<c*((k:ℝ)*(S*R^a)) := by linarith only [strict]
  exact (not_lt_of_ge h) (max_lt ((div_lt_iff₀ (mul_pos kp positive)).mpr (b₀.trans_lt ub))
    ((div_lt_iff₀ (mul_pos kp positive)).mpr (b₁.trans_lt ub)))

theorem Pencil.RawDegrees.plane_exterior {D : ℕ} {p : Parameters} {a b S : ChordExtension.Family}
    (data : Pencil.RawDegrees D .plane p a b S) (even : Even p.m) (hd : p.d=p.m-1)
    (ha : 0<p.α) (cap : p.α≤1) (ht : 0≤p.θ) (σ : ℚ) :
    let A := energyFamily p σ a b S
    ∃ L : ℚ, ∃ K : Set Hilbert16Target.Plane, IsCompact K ∧ ∀ k : ℚ, max 0 L<k → ∀ ε : ℝ, 0<ε →
      equilibria ((A.appendixFamily D p.m .plane k 0 0).field ε)⊆K := by
  intro A
  let ds := (Allocation.evenDegree D).toNat-p.m
  let j := Family.correctionOrder D p.m
  have hm := data.order
  have hodd : Odd j := by
    dsimp [j,Family.correctionOrder]
    split
    · exact Nat.Even.sub_odd (by omega) even (by decide : Odd 1)
    · exact even.add_odd (by decide : Odd 1)
  obtain ⟨c,cp,B,Bp,gap⟩ := p.power_direction_gap hm even hd ha ht hodd
  obtain ⟨s,sp,E,_,speed⟩ := data.exterior rfl cap
  let d := max B E
  obtain ⟨C₀,p₀,b₀⟩ := PlaneBounds.growth A.U
  obtain ⟨C₁,p₁,b₁⟩ := PlaneBounds.growth A.V
  let C := max C₀ C₁/s
  have degree : (Allocation.numeratorBudget D .plane).toNat=ds+j := by
    have fit := data.speed_order
    dsimp [ds,j,Allocation.evenDegree,Allocation.numeratorBudget,Family.correctionOrder] at *
    split_ifs <;> omega
  have cu : A.U.totalDegree≤ds+j := degree ▸ data.perturbation_le σ 0
  have cv : A.V.totalDegree≤ds+j := degree ▸ data.perturbation_le σ 1
  have bound (w : Hilbert16Target.Plane) (far : d≤boxSize (w 0) (w 1)) :
      let R := boxSize (w 0) (w 1)
      0<atPoint A.S w*R^j ∧ |atPoint A.U w|≤C*(atPoint A.S w*R^j) ∧ |atPoint A.V w|≤C*(atPoint A.S w*R^j) := by
    intro R
    have one : 1≤R := le_max_left ..
    have rp := zero_lt_one.trans_le one
    have hs : s*R^ds≤atPoint A.S w := by
      change _≤atPoint (atEnergy p σ S) w
      rw [read_atEnergy]
      exact speed _ _ _ ((le_max_right ..).trans far)
    have ub (P : QPoly) {k : ℝ} (kp : 0<k) (kk : k ≤ max C₀ C₁) (dg : P.totalDegree≤ds+j)
        (grow : ∀ x y v : ℝ, 1≤v → |x|≤v → |y|≤v → |point x y P|≤k*v^P.totalDegree) :
        |atPoint P w|≤C*(atPoint A.S w*R^j) := by
      rw [atPoint_eq_point]
      have raw := grow (w 0) (w 1) R one ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))
      apply raw.trans
      apply (mul_le_mul kk (pow_le_pow_right₀ one dg) (pow_nonneg rp.le _) (kp.le.trans kk)).trans
      rw [pow_add]
      have prod := mul_le_mul_of_nonneg_right hs (pow_nonneg rp.le j)
      dsimp only [C]
      rw [div_mul_eq_mul_div,le_div_iff₀ sp]
      linarith only [mul_le_mul_of_nonneg_left prod (kp.le.trans kk)]
    exact ⟨mul_pos ((mul_pos sp (pow_pos rp _)).trans_le hs) (pow_pos rp _),
      ub _ p₀ (le_max_left ..) cu b₀,ub _ p₁ (le_max_right ..) cv b₁⟩
  obtain ⟨N,large⟩ := exists_nat_gt (C/c)
  refine ⟨N,Icc ![-d,-d] ![d,d],isCompact_Icc,?_⟩
  intro k big ε ep w eq
  have kp : (0:ℝ)<k := by exact_mod_cast ((le_max_left ..).trans_lt big : (0:ℚ)<k)
  have limit : C<c*k := by
    have kn : (N:ℝ)<k := by exact_mod_cast ((le_max_right ..).trans_lt big : (N:ℚ)<k)
    linarith only [(div_lt_iff₀ cp).mp (large.trans kn)]
  have near : boxSize (w 0) (w 1)<d := by
    by_contra! far
    have no := A.power_correction_outside (a:=j) (fun v hv => gap v ((le_max_left ..).trans hv))
      bound kp limit ep far
    apply no
    simpa [Family.appendixFamily,Family.powerCoefficient,j] using eq
  have left := abs_le.mp ((le_max_left ..).trans ((le_max_right ..).trans near.le) : |w 0|≤d)
  have right := abs_le.mp ((le_max_right ..).trans ((le_max_right ..).trans near.le) : |w 1|≤d)
  exact ⟨fun i => by fin_cases i; exact left.1; exact right.1,fun i => by fin_cases i; exact left.2; exact right.2⟩

end Waterdrop
