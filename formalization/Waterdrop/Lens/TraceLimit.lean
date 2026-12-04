module

public import Waterdrop.Lens.TraceForms

/-! On the actual branch each rational representative agrees with a
continuous model at fixed α. The apparent 1/θ singularity cancels before
taking a limit. One admissible interval of θ works for every slot. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.BottomTrace
open ChordExtension Set Filter
open scoped Topology

def model (m d : ℕ) (α : ℚ) (s : Slot) (θ z u : ℝ) : ℝ :=
  match s with
  | .plain a j => z^a*u^j
  | .tangent j => spatialSlope m d α θ z*((m:ℝ)⁻¹*u^j)/ordinateSlope d θ u
  | .shifted a k =>
    let j₁ : ℝ := slope α (m*d)
    let j₀ := (1-(α:ℝ))^(m*d)-j₁*(1-α)
    let low := ((1-m)*j₁*z-m*j₀)*(z^a*u^k)
    ((z^a*u^k)*u^d-θ*d*u^(d-1)*low/((m:ℝ)*(1-d))) / ordinateSlope d θ u

def arcModel (m d : ℕ) (α : ℚ) (s : Slot) (q : ℝ × ℝ) : ℝ :=
  let z := (coordZ α).eval q.2
  model m d α s q.1 z (ordinate m d α q.1 z)

theorem arcModel_continuousAt (m d : ℕ) (α : ℚ) (s : Slot) (x : ℝ) :
    ContinuousAt (arcModel m d α s) (0,x) := by
  let z := fun q : ℝ × ℝ => (coordZ α).eval q.2
  have hz : ContinuousAt z (0,x) := (coordZ α).continuous.continuousAt.comp continuousAt_snd
  have hu : ContinuousAt (fun q : ℝ × ℝ => ordinate m d α q.1 (z q)) (0,x) :=
    (ordinate_germ m d α (z (0,x))).1.continuousAt.comp (f := fun q : ℝ × ℝ => (q.1,z q)) (continuousAt_fst.prodMk hz)
  have den : ContinuousAt (fun q : ℝ × ℝ => ordinateSlope d q.1 (ordinate m d α q.1 (z q))) (0,x) := by
    unfold ordinateSlope
    fun_prop
  have nz : ordinateSlope d 0 (ordinate m d α 0 (z (0,x))) ≠ 0 := by simp [ordinateSlope]
  change ContinuousAt (fun q : ℝ × ℝ => model m d α s q.1 (z q) (ordinate m d α q.1 (z q))) (0,x)
  cases s with
  | plain a j => exact (hz.pow a).mul (hu.pow j)
  | tangent j =>
    apply ContinuousAt.div _ den nz
    dsimp [spatialSlope]
    fun_prop
  | shifted a k =>
    apply ContinuousAt.div _ den nz
    fun_prop

theorem arcModel_zero {m : ℕ} (hm : 0<m) (d : ℕ) (α : ℚ) (s : Slot) (x : ℝ) :
    arcModel m d α s (0,x) = ((coordZ α).eval x)^(s.power m d) := by
  have mp : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  cases s <;> simp [arcModel,model,ordinate_zero,spatialSlope,ordinateSlope,Slot.power,
    pow_add,pow_mul,mul_assoc]
  field_simp [mp]

private theorem exact_model {m d : ℕ} (hm : 2≤m) {α θ : ℚ} (ha : 0<α) (ht : 0<θ) (x : ℝ) (s : Slot)
    (valid : s.valid d)
    (root : let z := (coordZ α).eval x
            let u := ordinate m d α θ z
            u+(θ:ℝ)*u^d = z^m+θ*realSecant α (m*d) z)
    (tangent : let z := (coordZ α).eval x
               let u := ordinate m d α θ z
               0 < ordinateSlope d θ u ∧
               ordinateSlope d θ u*((slope α m:ℝ)+(scaleY m α/α)*deriv (bottomGraph m d α θ) x) =
                 spatialSlope m d α θ z) :
    let p := Parameters.mk m d α θ
    read p (pull p (components p s)) x = arcModel m d α s (θ,x) := by
  let p := Parameters.mk m d α θ
  let z := (coordZ α).eval x
  let u := ordinate m d α θ z
  let y := bottomGraph m d α θ x
  have ident := read_pull p (components p s) x tangent.2
  have Y : point x y p.Y = u := point_graph_y hm d ha θ x
  have Z : point x y p.z = z := point_z p x y
  have mon (a j : ℕ) : point x y (monom p a j) = z^a*u^j := by simp [monom,Z,Y]
  change ordinateSlope d θ u * read p (pull p (components p s)) x =
    ordinateSlope d θ u*point x y (components p s).1 + spatialSlope m d α θ z*point x y (components p s).2 at ident
  change read p (pull p (components p s)) x = model m d α s θ z u
  cases s with
  | plain a j =>
    exact mul_left_cancel₀ tangent.1.ne' (by simpa [components,mon,model] using ident)
  | tangent j =>
    apply (eq_div_iff tangent.1.ne').mpr
    simpa [components,point_scale,Y,p,model,mul_comm] using ident
  | shifted a k =>
    apply (eq_div_iff tangent.1.ne').mpr
    let j₁ : ℝ := slope α (m*d)
    let j₀ := (1-(α:ℝ))^(m*d)-j₁*(1-α)
    let V := z^a*u^k
    let D := (m:ℝ)*(1-d)
    let low := ((1-m)*j₁*z-m*j₀)*V
    have lowEv : point x y (lower p) = (1-m)*j₁*z-m*j₀ := by
      rw [lower,map_sub,point_scale,Z]
      simp [point,intercept,p,j₀,j₁]
    have divEv : (divisor p:ℝ) = D := by simp [divisor,p,D]
    let A := (-(m:ℝ)*u*V/θ-low)/D
    let B := z*V/((θ:ℝ)*D)
    have ac : point x y (components p (.shifted a k)).1 = A := by
      simp only [components,point_scale,map_sub,map_mul,divEv,Y,lowEv,mon,Rat.cast_neg,
        Rat.cast_inv,Rat.cast_div,Rat.cast_natCast]
      change D⁻¹*((-(m:ℝ)/θ)*(u*V)-low) = A
      simp only [A,div_eq_mul_inv]
      ring
    have bc : point x y (components p (.shifted a k)).2 = B := by
      simp only [components,point_scale,map_mul,map_pow,monom,Y,Z,Rat.cast_inv,Rat.cast_mul,divEv]
      change ((θ:ℝ)*D)⁻¹*(z*V)=B
      exact (div_eq_inv_mul ..).symm
    have eqn : u+(θ:ℝ)*u^d = z^m+θ*(j₁*z+j₀) := by
      dsimp only at root
      convert root using 1
      dsimp [realSecant,j₀,j₁,z]
      ring
    have identity : ordinateSlope d θ u*A + spatialSlope m d α θ z*B = V*u^d-θ*d*u^(d-1)*low/D := by
      obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by change 1<d at valid; omega : d ≠ 0)
      have npos : 0 < (N:ℝ) := by exact_mod_cast (by change 1<N+1 at valid; omega : 0<N)
      have nz : ((M:ℝ)+1)*(1-((N:ℝ)+1)) ≠ 0 := mul_ne_zero (by positivity) (by linarith)
      have th : (θ:ℝ)≠0 := by exact_mod_cast ht.ne'
      simpa only [A,B,D,low,ordinateSlope,spatialSlope,j₁,Nat.cast_succ,Nat.succ_sub_one,
        neg_mul] using shifted_trace M N z u (θ:ℝ) j₁ j₀ V eqn th nz
    rw [mul_comm,ident,ac,bc]
    exact identity

/-- The rational form for every valid slot has the specified continuous
readout on the same bottom graph at every sufficiently small rational θ. -/
theorem exact_on_arc {m : ℕ} (hm : 2≤m) (d : ℕ) {α : ℚ} (ha : 0<α) (ha' : α<1) :
    ∃ θ₀ > (0:ℝ), ∀ θ : ℚ, 0<θ → (θ:ℝ)<θ₀ → ∀ s : Slot, s.valid d → ∀ x ∈ Icc (-1:ℝ) 1,
      let p := Parameters.mk m d α θ
      read p (pull p (components p s)) x = arcModel m d α s (θ,x) := by
  obtain ⟨T,hT,both⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((graph_tangent hm d ha ha').and (ordinate_regular ha ha' m d))
  refine ⟨T,hT,?_⟩
  intro θ ht small s valid x hx
  obtain ⟨tan,ord⟩ := both (show (θ:ℝ) ∈ Ioo (0:ℝ) T from ⟨by exact_mod_cast ht,small⟩)
  exact exact_model hm ha ht x s valid ((ord _ (coord_mem ha hx)).2.2.1.self_of_nhds) (tan x hx)

end Waterdrop.Lens.BottomTrace
