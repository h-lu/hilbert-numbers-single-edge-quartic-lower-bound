module

public import Waterdrop.Lens.BottomBranch

/-! The physical bottom graph in (x,y). Exact evaluation connects its implicit
ordinate to the rational Hamiltonian and to the orientation of the edge. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens
open Set Filter Polynomial ChordExtension
open scoped Topology ContDiff Polynomial

def scaleY (m : ℕ) (α : ℚ) : ℝ := (m.choose 2:ℝ)*(α:ℝ)^2

theorem scaleY_pos {m : ℕ} (hm : 2 ≤ m) {α : ℚ} (ha : 0 < α) : 0 < scaleY m α := by
  have ch : (0:ℝ) < m.choose 2 := by exact_mod_cast Nat.choose_pos hm
  have ap : (0:ℝ) < α := by exact_mod_cast ha
  exact mul_pos ch (sq_pos_of_pos ap)

theorem coord_mem {α : ℚ} (ha : 0 < α) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    (coordZ α).eval x ∈ Icc (1-α:ℝ) (1+α) := by
  have ar : 0 < (α:ℝ) := by exact_mod_cast ha
  simp only [coordZ,eval_add,eval_one,eval_C,eval_X,eval_mul]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 ar.le,mul_le_mul_of_nonneg_left hx.2 ar.le]

theorem linePoly_value (α : ℚ) (k : ℕ) (x : ℝ) :
    (linePoly α k).eval x = realSecant α k ((coordZ α).eval x) := by
  simp [linePoly,realSecant]

def bottomGraph (m d : ℕ) (α : ℚ) (θ x : ℝ) : ℝ :=
  (ordinate m d α θ ((coordZ α).eval x)-(linePoly α m).eval x)/scaleY m α

def baseGraph (m : ℕ) (α : ℚ) : ℝ[X] :=
  C (scaleY m α)⁻¹*((coordZ α)^m-linePoly α m)

theorem bottomGraph_zero (m d : ℕ) (α : ℚ) : bottomGraph m d α 0 = (baseGraph m α).eval := by
  funext x
  simp [bottomGraph,ordinate_zero,baseGraph,div_eq_mul_inv,mul_comm]

theorem bottomGraph_analyticAt (m d : ℕ) (α : ℚ) (x : ℝ) :
    ContDiffAt ℝ ω (Function.uncurry (bottomGraph m d α)) (0,x) := by
  let c := fun q : ℝ × ℝ => (q.1,(coordZ α).eval q.2)
  have hc : ContDiff ℝ ω c := by dsimp [c,coordZ]; simp; fun_prop
  have hL : ContDiff ℝ ω (fun q : ℝ × ℝ => (linePoly α m).eval q.2) := by
    simp [linePoly,coordZ]; fun_prop
  exact (((ordinate_germ m d α ((coordZ α).eval x)).1.comp (0,x) hc.contDiffAt).sub
    hL.contDiffAt).div_const _

theorem graph_uniform_jets (m d : ℕ) (α : ℚ) (k : ℕ) :
    TendstoUniformlyOn (fun θ => iteratedDeriv k (bottomGraph m d α θ))
      (iteratedDeriv k (baseGraph m α).eval) (𝓝 0) (Icc (-1:ℝ) 1) := by
  simpa only [Function.uncurry_apply_pair,bottomGraph_zero] using
    CompactBranch.uniform_iterated_slice (F := Function.uncurry (bottomGraph m d α)) isCompact_Icc
      (fun x _ => bottomGraph_analyticAt m d α x) k

theorem baseGraph_curvature {m : ℕ} (hm : 2 ≤ m) {α : ℚ} (ha : 0 < α) (x : ℝ) :
    (baseGraph m α).derivative.derivative.eval x = 2*((coordZ α).eval x)^(m-2) := by
  have dz : (coordZ α).derivative = C (α:ℝ) := by simp [coordZ]
  have dl : (linePoly α m).derivative = C (slope α m:ℝ)*C (α:ℝ) := by simp [linePoly,dz]
  have factor : (m:ℝ)*((m-1:ℕ):ℝ) = 2*(m.choose 2:ℝ) := by
    exact_mod_cast (by simpa [Nat.descFactorial_succ,Nat.factorial,mul_comm] using
      Nat.descFactorial_eq_factorial_mul_choose m 2 : m*(m-1)=2*m.choose 2)
  have nz := (scaleY_pos hm ha).ne'
  simp only [baseGraph,derivative_sub,dl,← C_mul,derivative_C,sub_zero,derivative_pow,
    dz,derivative_mul,zero_mul,zero_add,mul_zero,add_zero,eval_mul,eval_C,eval_pow]
  simp only [Nat.sub_sub]
  change (scaleY m α)⁻¹ * _ = _
  rw [inv_mul_eq_iff_eq_mul₀ nz]
  dsimp [scaleY]
  linear_combination ((coordZ α).eval x)^(m-2)*(α:ℝ)^2*factor

theorem eval_coordinates (p : Parameters) (x y : ℝ) :
    point x y p.Y = (linePoly p.α p.m).eval x + scaleY p.m p.α*y ∧
    point x y p.Δ = (point x y p.Y + (p.θ:ℝ)*(point x y p.Y)^p.d -
      (((coordZ p.α).eval x)^p.m + p.θ*realSecant p.α (p.m*p.d) ((coordZ p.α).eval x)))/scaleY p.m p.α ∧
    point x y p.H = -y*point x y p.Δ := by
  simp [point,Parameters.Y,Parameters.z,Parameters.line,Parameters.Δ,Parameters.β,Parameters.H,
    coordZ,linePoly,scaleY,realSecant,div_eq_mul_inv]
  ring

/-- At θ=0 the physical polynomial H is g₀ y−y². -/
theorem undeformed_energy {m : ℕ} (hm : 2≤m) (d : ℕ) {α : ℚ} (ha : 0<α) (x y : ℝ) :
    point x y (Parameters.mk m d α 0).H=(baseGraph m α).eval x*y-y^2 := by
  let p := Parameters.mk m d α 0
  obtain ⟨yc,dc,hc⟩ := eval_coordinates p x y
  change point x y p.H=_
  rw [hc,dc,yc]
  simp only [p,Rat.cast_zero,zero_mul,add_zero,baseGraph,eval_mul,eval_C,eval_sub,eval_pow]
  field_simp [(scaleY_pos hm ha).ne']
  ring

/-- All estimates on [-1,1] refer to the same branch, with its true endpoint
values. The analytic local extensions also give ordinary derivatives there. -/
theorem graph_geometry {m : ℕ} (hm : 2 ≤ m) (d : ℕ) {α : ℚ} (ha : 0 < α) (ha' : α < 1) :
    ∃ θ₀ > (0:ℝ), ∀ θ : ℚ, 0 < θ → (θ:ℝ) < θ₀ →
      let p := Parameters.mk m d α θ
      let g := bottomGraph m d α θ
      (∀ x ∈ Icc (-1:ℝ) 1, ContDiffAt ℝ ω g x ∧
        point x (g x) p.Y = ordinate m d α θ ((coordZ α).eval x) ∧
        0 < point x (g x) p.Y ∧ ((coordZ α).eval x)^m ≤ point x (g x) p.Y ∧
        point x (g x) p.Δ = 0 ∧ point x (g x) p.H = 0 ∧ 0 < iteratedDeriv 2 g x) ∧
      g (-1)=0 ∧ g 1=0 ∧ StrictConvexOn ℝ (Icc (-1:ℝ) 1) g ∧
      (∀ x ∈ Ioo (-1:ℝ) 1, g x < 0) ∧
      (∀ x ∈ Ioo (-1:ℝ) 1, ∀ y ∈ Ioo (g x) 0,
        ((coordZ α).eval x)^m < point x y p.Y ∧ 0 < point x y p.Δ ∧ 0 < point x y p.H) := by
  have ar : 0 < (α:ℝ) := by exact_mod_cast ha
  have small : (α:ℝ) < 1 := by exact_mod_cast ha'
  have βp := scaleY_pos hm ha
  let I := Icc (-1:ℝ) 1
  have curve : ∀ᶠ θ : ℝ in 𝓝 0, ∀ x ∈ I,
      ContDiffAt ℝ ω (Function.uncurry (bottomGraph m d α)) (θ,x) ∧ 0 < iteratedDeriv 2 (bottomGraph m d α θ) x := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have sm := bottomGraph_analyticAt m d α x
    have curv : 0 < iteratedDeriv 2 (bottomGraph m d α 0) x := by
      have der (f : ℝ[X]) : deriv f.eval = f.derivative.eval := funext fun u => f.deriv
      rw [bottomGraph_zero]
      simp only [show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero,der,baseGraph_curvature hm ha]
      exact mul_pos (by norm_num) (pow_pos ((sub_pos.mpr small).trans_le (coord_mem ha hx).1) _)
    exact (sm.eventually (by simp)).and ((CompactBranch.analyticAt_iterated_slice sm 2).continuousAt.eventually
      (lt_mem_nhds curv))
  obtain ⟨θ₀,θp,range⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((curve.filter_mono nhdsWithin_le_nhds).and (ordinate_regular ha ha' m d))
  refine ⟨θ₀,θp,?_⟩
  intro θ ht hθ p g
  have tp : (0:ℝ) < θ := by exact_mod_cast ht
  obtain ⟨cg,ord⟩ := range (show (θ:ℝ) ∈ Ioo (0:ℝ) θ₀ from ⟨tp,hθ⟩)
  have data (x : ℝ) (hx : x ∈ I) := ord ((coordZ α).eval x) (coord_mem ha hx)
  have Y (x : ℝ) : point x (g x) p.Y = ordinate m d α θ ((coordZ α).eval x) := by
    rw [(eval_coordinates ..).1]
    change _ + scaleY m α*((_-_)/scaleY m α) = _
    field_simp [βp.ne']
    ring
  have eqΔ (x : ℝ) (hx : x ∈ I) : point x (g x) p.Δ = 0 := by
    rw [(eval_coordinates ..).2.1,Y,(data x hx).2.2.1.self_of_nhds,sub_self,zero_div]
  have endVal (x : ℚ) (hx : x = -1 ∨ x = 1) (hI : (x:ℝ) ∈ I) : g x = 0 := by
    let z := (coordZ α).eval (x:ℝ)
    have zp : 0 < z := (sub_pos.mpr small).trans_le (coord_mem ha hI).1
    have eqn : z^m + (θ:ℝ)*(z^m)^d = z^m + θ*realSecant α (m*d) z := by
      rw [← pow_mul,← linePoly_value, line_end ha.ne' _ hx]
    have same := ((data x hI).2.2.2.1 (z^m) (pow_nonneg zp.le _)).mp eqn
    change (ordinate m d α θ z-_)/_ = 0
    rw [← same,line_end ha.ne' _ hx]
    simp [z]
  have el : g (-1)=0 := by simpa using endVal (-1) (Or.inl rfl) (by norm_num [I])
  have er : g 1=0 := by simpa using endVal 1 (Or.inr rfl) (by norm_num [I])
  have sm (x : ℝ) (hx : x ∈ I) : ContDiffAt ℝ ω g x :=
    ((cg x hx).1.comp x (contDiffAt_const.prodMk contDiffAt_id))
  have convex : StrictConvexOn ℝ I g := strictConvexOn_of_deriv2_pos' (convex_Icc ..)
    (fun x hx => (sm x hx).continuousAt.continuousWithinAt) (fun x hx => by
      change 0 < deriv (deriv g) x
      simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (cg x hx).2)
  refine ⟨fun x hx => ⟨sm x hx,Y x,Y x ▸ (data x hx).2.1,Y x ▸ (data x hx).2.2.2.2.1,
    eqΔ x hx,by rw [(eval_coordinates ..).2.2,eqΔ x hx,mul_zero],(cg x hx).2⟩,el,er,convex,?_,?_⟩
  · intro x hx
    simpa [el,er] using convex.lt_on_openSegment (by norm_num [I] : (-1:ℝ) ∈ I)
      (by norm_num [I] : (1:ℝ) ∈ I) (by norm_num) (Ioo_subset_openSegment hx)
  · intro x hx y hy
    have hI := Ioo_subset_Icc_self hx
    have lt : point x (g x) p.Y < point x y p.Y := by
      rw [(eval_coordinates ..).1,(eval_coordinates ..).1]
      exact add_lt_add_right (mul_lt_mul_of_pos_left hy.1 βp) _
    have dv := data x hI
    have lp := (data x hI).2.1
    rw [← Y x] at lp
    have ltP := power_left_strictMonoOn d tp.le lp.le (lp.trans lt).le lt
    have dg : 0 < point x y p.Δ := by
      rw [(eval_coordinates ..).2.1]
      apply div_pos _ βp
      rw [← dv.2.2.1.self_of_nhds,← Y x]
      exact sub_pos.mpr ltP
    exact ⟨(Y x ▸ dv.2.2.2.2.1).trans_lt lt,dg,by rw [(eval_coordinates ..).2.2]; exact mul_pos (neg_pos.mpr hy.2) dg⟩

end Waterdrop.Lens
