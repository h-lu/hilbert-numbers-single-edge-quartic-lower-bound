module

public import Waterdrop.Analysis.WindowLimit
public import Waterdrop.Pencil.ResidueNormalization

/-! The smooth part of the normalized moving residue and its explicit
complex limit (4.2). All compact-window derivatives are real input derivatives. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Finset Filter Complex
open scoped Polynomial Topology

theorem limitingNode_ne_sign {n h : ℕ} {η : ℝ} (hη : 0<η) (t : ℝ) :
    limitingNode n h η t ≠ (nodeSign n (h+1):ℂ) := by
  unfold limitingNode rootLimit
  rw [ne_eq,div_eq_iff (sub_ne_zero.mpr (real_ne_platform hη n (h+1) t))]
  intro eq
  have nz := ofReal_ne_zero.mpr (nodeSign_ne n (h+1))
  exact platform_ne_next n h η (by linear_combination -(mul_left_cancel₀ nz eq))

/-- Regularity, nonzero normalized value, and exclusion of all fixed nodes
for the actual branch. -/
theorem moving_regular {n s h : ℕ} (hh : h<n) {η : ℝ} (hη : 0<η) (γ t : ℝ) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 (0,t), x.1 ≠ 0 →
      let v := movingValue n s h η γ x.1 x.2
      let w := movingPole n s h η γ x.1 x.2
      (pencilAt n s η γ x.1 x.2).IsRoot w ∧ v ≠ 0 ∧ ∀ i<n, w ≠ (fixedNode n x.1 i : ℂ) := by
  let c := fun i => (nodeSign n (i+1):ℂ)
  have ger := normalizedBranch_simple (s := s) hh (platform n η) c γ (t:ℂ)
    (fun i _ => ofReal_ne_zero.mpr (nodeSign_ne n (i+1))) (platform_ne_next n h η)
    (real_ne_platform hη n h t) (real_ne_platform hη n (h+1) t)
  have embed : Continuous (fun q : ℝ × ℝ => ((q.1:ℂ),(q.2:ℂ))) := by fun_prop
  have pull : Tendsto (fun q : ℝ × ℝ => ((q.1:ℂ),(q.2:ℂ))) (𝓝 (0,t)) (𝓝 (0,(t:ℂ))) := by
    simpa using (embed.continuousAt (x := (0,t))).tendsto
  have nonzero := (movingValue_smooth (s := s) hh hη γ t).continuousAt.eventually_ne
    (y := 0) (by dsimp; rw [movingValue_zero hh hη]; exact limitingNode_ne_zero hη t)
  filter_upwards [pull.eventually ger,nonzero] with x hx nz ht
  have data := hx (ofReal_ne_zero.mpr ht)
  refine ⟨data.1,nz,fun i hi hit => data.2.1 ?_⟩
  change (nodal (range n) (fun j => c j*(x.1:ℂ)^(n-j))).eval (movingPole n s h η γ x.1 x.2) = 0
  rw [hit,show (fixedNode n x.1 i:ℂ)=c i*(x.1:ℂ)^(n-i) by simp [fixedNode,SeparatedMoments.node,c]]
  exact eval_nodal_at_node (v := fun j => c j*(x.1:ℂ)^(n-j)) (mem_range.mpr hi)

/-- Spatial prime in (B.1) tends to the derivative of the affine limiting equation. -/
theorem spatialSlope_zero {n s h : ℕ} (hh : h<n) (η γ t : ℝ) (v : ℂ) :
    spatialSlope n s h η γ 0 t v = platform n η (h+1)-(t:ℂ) := by
  unfold spatialSlope
  rw [ofReal_zero,show normalized n s h (platform n η) (fun i => (nodeSign n (i+1):ℂ)) γ 0 t =
    (fun z => (platform n η (h+1)-(t:ℂ))*z-(nodeSign n (h+1):ℂ)*(platform n η h-(t:ℂ))) from
    funext (normalized_zero s hh _ _ _ _)]
  exact (((hasDerivAt_id' v).const_mul (platform n η (h+1)-(t:ℂ))).sub_const _).deriv.trans (mul_one _)

/-- A second spatial derivative of the regular equation controls the first
input derivative of the spatial prime along a branch. -/
private theorem slope_smooth {n s h : ℕ} (Z c : ℕ → ℂ) (γ t v : ℂ) (hv : v ≠ 0)
    (hc : ∀ i<n, c i ≠ 0) :
    ContDiffAt ℂ 1 (fun x : (ℂ × ℂ) × ℂ => deriv (normalized n s h Z c γ x.1.1 x.1.2) x.2)
      ((0,t),v) := by
  let F := fun x : (ℂ × ℂ) × ℂ => normalized n s h Z c γ x.1.1 x.1.2 x.2
  have H : ContDiffAt ℂ (1+1) F ((0,t),v) := normalized_smooth hv hc
  have smooth : ContDiffAt ℂ 1 (fun x => fderiv ℂ F x ((0,1) : (ℂ × ℂ) × ℂ)) ((0,t),v) :=
    H.fderiv_right_succ.clm_apply contDiffAt_const
  apply smooth.congr_of_eventuallyEq
  filter_upwards [H.eventually (by norm_num)] with x hx
  exact CompactBranch.deriv_slice (hx.differentiableAt (by norm_num))

private theorem units_zero {n h : ℕ} (m : ℕ → ℕ) (c : ℕ → ℂ) (v : ℂ) :
    ResidueScales.units n h m c 0 v = 1 := by
  have a (i : ℕ) (hi : i ∈ range h) : ResidueScales.innerUnit c h i 0 v = 1 := by
    have := mem_range.mp hi
    simp [ResidueScales.innerUnit,zero_pow (show h-i≠0 by omega)]
  have b (i : ℕ) (hi : i ∈ Ico (h+1) n) : ResidueScales.outerUnit c h i 0 v = 1 := by
    have := (mem_Ico.mp hi).1
    simp [ResidueScales.outerUnit,zero_pow (show i-h≠0 by omega)]
  simp [ResidueScales.units,Finset.prod_eq_one (fun i hi => by rw [a i hi,one_pow] :
    ∀ i ∈ range h, ResidueScales.innerUnit c h i 0 v ^ m i = 1),
    Finset.prod_eq_one (fun i hi => by rw [b i hi,one_pow] :
    ∀ i ∈ Ico (h+1) n, ResidueScales.outerUnit c h i 0 v ^ m i = 1)]

def branchProfile (n s L k q h : ℕ) (η γ τ t : ℝ) : ℂ :=
  residueProfile n s L k q h η γ τ t (movingValue n s h η γ τ t)

private theorem branchProfile_smooth {n s L k q h : ℕ} (hh : h<n) {η : ℝ} (hη : 0<η) (γ t : ℝ) :
    ContDiffAt ℝ 1 (fun x : ℝ × ℝ => branchProfile n s L k q h η γ x.1 x.2) (0,t) := by
  let c := fun i => (nodeSign n (i+1):ℂ)
  let m := multiplicity n L k
  let v := fun x : ℝ × ℝ => movingValue n s h η γ x.1 x.2
  have hv : ContDiffAt ℝ 1 v (0,t) := movingValue_smooth hh hη γ t
  have hv0 : v (0,t) = limitingNode n h η t := movingValue_zero hh hη γ t
  have nz : v (0,t) ≠ 0 := hv0 ▸ limitingNode_ne_zero hη t
  have nc : v (0,t) ≠ c h := hv0 ▸ limitingNode_ne_sign hη t
  have hc (i : ℕ) : c i ≠ 0 := ofReal_ne_zero.mpr (nodeSign_ne n _)
  let T := fun x : ℝ × ℝ => (x.1:ℂ)
  have scale : ContDiffAt ℝ 1 T (0,t) := (ofRealCLM.contDiff.comp contDiff_fst).contDiffAt
  let z := fun x : ℝ × ℝ => ((T x,(x.2:ℂ)),v x)
  have sz : ContDiffAt ℝ 1 z (0,t) :=
    (scale.prodMk (ofRealCLM.contDiff.comp contDiff_snd).contDiffAt).prodMk hv
  have sp := (slope_smooth (n := n) (s := s) (h := h) (platform n η) c γ t (v (0,t))
    nz (fun i _ => hc i)).restrict_scalars ℝ
  have atz : z (0,t) = ((0,(t:ℂ)),v (0,t)) := by simp [z,T]
  rw [← atz] at sp
  have slope : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => spatialSlope n s h η γ x.1 x.2 (v x)) (0,t) :=
    sp.comp (f := z) (0,t) sz
  have inner (i : ℕ) : ContDiffAt ℝ 1 (fun x => ResidueScales.innerUnit c h i (T x) (v x)) (0,t) :=
    by
      simp only [ResidueScales.innerUnit,div_eq_mul_inv]
      exact contDiffAt_const.sub ((contDiffAt_const.mul (scale.pow _)).mul (hv.inv nz))
  have outer (i : ℕ) : ContDiffAt ℝ 1 (fun x => ResidueScales.outerUnit c h i (T x) (v x)) (0,t) :=
    contDiffAt_const.sub (((scale.pow _).mul hv).div_const (c i))
  have un : ContDiffAt ℝ 1 (fun x => ResidueScales.units n h m c (T x) (v x)) (0,t) :=
    (contDiffAt_prod (fun i _ => (inner i).pow (m i))).mul (contDiffAt_prod (fun i _ => (outer i).pow (m i)))
  unfold branchProfile residueProfile
  dsimp only
  simp only [div_eq_mul_inv]
  apply (hv.pow _).mul (((((hv.sub contDiffAt_const).pow _).mul slope).mul un).inv ?_)
  change (_-c h)^_ * spatialSlope n s h η γ 0 t _ * ResidueScales.units n h m c ((0:ℝ):ℂ) _ ≠ 0
  rw [ofReal_zero,units_zero,spatialSlope_zero hh,mul_one]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr nc)) (sub_ne_zero.mpr (real_ne_platform hη _ _ _).symm)

def residueModel (n L k q h : ℕ) (η t : ℝ) : ℂ :=
  let l := residueOrder n L k h
  let d := ResidueScales.d q h (multiplicity n L k)
  Neg.neg ((nodeSign n (h+1):ℂ)^(d-l) * ((t:ℂ)-platform n η h)^d /
    ((platform n η (h+1)-platform n η h)^l * ((t:ℂ)-platform n η (h+1))^(d+1-l)))

/-- At an active label the literal coefficient in (4.2) is 4, and the
central order loses one precisely on the suffix used for interpolation. -/
theorem active_residueModel {n h : ℕ} (active : h+1 ∉ Allocation.marked n) (L k q : ℕ) (η t : ℝ) :
    let l := L-nodeIndicator (suffixNodes n k) h
    let d := ResidueScales.d q h (multiplicity n L k)
    residueModel n L k q h η t =
      -(4^(d-l)*((t:ℂ)-platform n η h)^d /
        ((platform n η (h+1)-platform n η h)^l*((t:ℂ)-platform n η (h+1))^(d+1-l))) := by
  simp [residueModel,residueOrder,nodeIndicator,markedNodes,nodeSign,active]

private theorem rootLimit_substitution (c A B t : ℂ) (hc : c ≠ 0) (ht : t ≠ B)
    (hab : A ≠ B) {l d : ℕ} (ord : l≤d) :
    (rootLimit c A B t)^d / ((rootLimit c A B t-c)^l * (B-t)) =
      -(c^(d-l)*(t-A)^d / ((B-A)^l*(t-B)^(d+1-l))) := by
  have den := sub_ne_zero.mpr ht
  have sub : rootLimit c A B t-c = c*(B-A)/(t-B) := by
    unfold rootLimit; field_simp; ring
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ord
  rw [sub,rootLimit,show l+b+1-l=b+1 by omega,show l+b-l=b by omega,
    show B-t= -(t-B) by ring]
  simp only [div_pow,mul_pow,pow_add,pow_one]
  field_simp [sub_ne_zero.mpr hab.symm]

theorem branchProfile_zero {n s L k q h : ℕ} (hh : h<n) {η : ℝ} (hη : 0<η) (γ t : ℝ)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q) :
    branchProfile n s L k q h η γ 0 t = residueModel n L k q h η t := by
  unfold branchProfile residueProfile
  dsimp only
  rw [movingValue_zero hh hη,ofReal_zero,units_zero,mul_one,spatialSlope_zero hh]
  apply rootLimit_substitution _ _ _ _ (ofReal_ne_zero.mpr (nodeSign_ne n _))
    (real_ne_platform hη n (h+1) t) (platform_ne_next n h η)
  have b := residue_budget_at hh budget
  unfold ResidueScales.d
  omega

theorem branchProfile_limit {n s L k q h : ℕ} (hh : h<n) {η : ℝ} (hη : 0<η) (γ : ℝ)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (u : ℝ) :
    WindowLimit (fun τ x => branchProfile n s L k q h η γ τ (g x))
      (fun x => residueModel n L k q h η (g x)) u := by
  let F := fun x : ℝ × ℝ => branchProfile n s L k q h η γ x.1 (g x.2)
  have sm : ContDiffAt ℝ 1 F (0,u) := (branchProfile_smooth hh hη γ (g u)).comp
    (f := fun q : ℝ × ℝ => (q.1,g q.2)) (0,u) (contDiff_fst.prodMk (hg.comp contDiff_snd)).contDiffAt
  have eqn : (fun x => F (0,x)) = fun x => residueModel n L k q h η (g x) :=
    funext fun x => branchProfile_zero hh hη γ (g x) budget
  rw [← eqn]
  exact WindowLimit.of_smooth sm

end Waterdrop.Pencil
