module

public import Waterdrop.Pencil.WindowEnds
public import Waterdrop.Analysis.WindowBrackets
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The cotangent brackets persist for the original period of one rational
pencil. Distinct windows select distinct real inputs. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Complex Finset Filter Set PlanarDynamics ResidueWeights
open scoped Polynomial Topology

def windowMultiplier (n L k q j : ℕ) (η : ℝ) :=
  let h := largestActive n j
  endMultiplier (windowEnd n j) n h (residueOrder n L k h) (ResidueScales.d q h (multiplicity n L k)) η

private theorem absolute_error {x y ε : ℝ} (h : dist x y < ε) : |y-x| < ε := by
  rwa [← Real.dist_eq,dist_comm]

private theorem weighted_model {n L k q j : ℕ} (hn : 0<n) (hj : j≤n) (η u : ℝ) :
    windowMultiplier n L k q j η u * windowModel n L k q j η u =
      (endRescaling (windowEnd n j) n L k q (largestActive n j) η u).re := by
  simp only [endRescaling,windowEnd_index hn hj,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  rfl

private theorem model_brackets {n L k q : ℕ} (hn : 0<n)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q) :
    ∃ U > (0:ℝ), ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ j : Fin (n+1),
      Nonempty (SignedBrackets (fun u => windowMultiplier n L k q j η u * windowModel n L k q j η u)
        (-U) U (crossing (windowOrder n L k q j))) := by
  let a := windowOrder n L k q
  let H := fun j : Fin (n+1) => ∑ i : Fin (a j), |crossing (a j) i|
  let U := (∑ j : Fin (n+1), H j)+1
  have Hpos (j : Fin (n+1)) : 0≤H j := sum_nonneg fun _ _ => abs_nonneg _
  have pos : 0<U := by dsimp only [U]; linarith [sum_nonneg (s := univ) (fun j _ => Hpos j)]
  refine ⟨U,pos,eventually_all.mpr fun j => ?_⟩
  have inside (i : Fin (a j)) : crossing (a j) i ∈ Set.Ioo (-U) U := by
    have hi : |crossing (a j) i|≤H j := single_le_sum (fun i _ => abs_nonneg (crossing (a j) i)) (mem_univ i)
    have hj : H j≤∑ b : Fin (n+1), H b := single_le_sum (fun b _ => Hpos b) (mem_univ j)
    exact abs_lt.mp (lt_of_le_of_lt (hi.trans hj) (lt_add_of_pos_right _ zero_lt_one))
  obtain ⟨B⟩ := readout_brackets (windowOrder_pos hn j budget) inside
  let h := largestActive n j
  let b := windowEnd n j
  have active : h+1 ∉ Allocation.marked n := (mem_filter.mp (largestActive_mem hn j)).2.1
  have hj : (j:ℕ)≤n := by have := j.isLt; omega
  have val := uniform_end_readout (L := L) (k := k) (q := q) active b (K := Set.Icc (-U) U) isCompact_Icc
  let f := fun η u => windowMultiplier n L k q j η u * windowModel n L k q j η u
  have eqn (η : ℝ) : (fun u => (endRescaling b n L k q h η u).re) = f η :=
    funext (fun u => (weighted_model hn hj η u).symm)
  change TendstoUniformlyOn (fun η u => (endRescaling b n L k q h η u).re) (readout (a j)) _ _ ∧
    TendstoUniformlyOn (fun η => deriv (fun u => (endRescaling b n L k q h η u).re)) (deriv (readout (a j))) _ _ at val
  have e : (fun η u => (endRescaling b n L k q h η u).re) = f := funext eqn
  rw [e] at val
  simp_rw [eqn] at val
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp val.1 _ (half_pos B.positive),
    Metric.tendstoUniformlyOn_iff.mp val.2 _ (half_pos B.positive)] with η v d
  have contain (i : Fin (a j)) {x : ℝ} (hx : x ∈ Set.Icc (B.left i) (B.right i)) : x ∈ Set.Icc (-U) U :=
    ⟨(B.endpoints i).1.le.trans hx.1,hx.2.trans (B.endpoints i).2.2.2.le⟩
  exact ⟨B.perturb (g := f η) (fun i x hx => absolute_error (v x (contain i hx)))
    (fun i x hx => absolute_error (d x (contain i hx)))⟩

private theorem window_derivative (P : ℝ → ℝ) (n j : ℕ) (η u : ℝ) :
    deriv (fun x => P (windowInput n j η x)) u =
      (η*height n j)*deriv P (windowInput n j η u) := by
  let f := fun y => P (center n j+y)
  change deriv (fun x => f ((η*height n j)*x)) u = _
  rw [deriv_comp_mul_left]
  dsimp only [f]
  rw [deriv_comp_const_add]
  rfl

/-- A single rational pencil realizes the full list of simple period zeros
indexed by its actual window orders, with the prescribed exact degrees.
The derivative here is in the original real input t. -/
theorem admissible_period_crossings {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let s := A.s.toNat
    let L := rule.order
    let k := A.k.toNat
    let Q := numeratorDegree n L A.qStar.toNat
    let idx := (j : Fin (n+1)) × Fin (windowOrder n L k (Q-k) j)
    ∃ (η γ τ K : ℚ) (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]),
      0<η ∧ 0<γ ∧ 0<K ∧ (τ:ℝ) ∈ Set.Ioo 0 1 ∧ R.Monic ∧ R.natDegree=Q ∧
      (A.correction=0 → R=X^Q ∧ c=0) ∧
      (∀ i<n, (R.map (Rat.castHom ℝ)).eval (fixedNode n τ i) ≠ 0) ∧
      let Rr := R.map (Rat.castHom ℝ)
      let Gc := G.map CoefficientFields.gaussianRationals.subtype
      let V := lastCoefficient n s L η γ τ Rr Gc c
      let P := fun t => imaginaryPeriod n s L η γ τ K t c (lift Rr) Gc
      lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*Gc-1 ∧
      V≠0 ∧ V.natDegree+1+k+A.correction.toNat=2*n ∧ (V.natDegree:ℤ)+1≤A.last ∧
      ∃ U > (0:ℝ), WindowRoots n s η γ τ (U+1) K ∧
      ∃ t : idx → ℝ, Function.Injective t ∧
        (∀ i, t i ∈ Set.Ioo 0 (1/2:ℝ) ∧ P (t i)=0 ∧ deriv P (t i)≠0 ∧
          ∃ u : ℝ, |u|<U ∧ t i=windowInput n i.1 η u) ∧
        Nonempty (SignedBrackets P 0 (1/2) t) := by
  classical
  let A := Allocation.parameters D m r rule
  let n := A.n.toNat
  let s := A.s.toNat
  let L := rule.order
  let k := A.k.toNat
  let Q := numeratorDegree n L A.qStar.toNat
  let q := Q-k
  let a := windowOrder n L k q
  let W := fun η j => windowMultiplier n L k q j η
  have sm (η : ℝ) (j : ℕ) : ContDiff ℝ 1 (W η j) := endMultiplier_smooth ..
  obtain ⟨hn,_,budget⟩ := admissible_orders ok
  obtain ⟨U,pos,model⟩ := model_brackets hn budget
  obtain ⟨b,hb,heights⟩ := admissible_weighted_period ok U pos.le W sm
  obtain ⟨b',hb',bands⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp model
  obtain ⟨η,hη,both⟩ := exists_rat_btwn (lt_min hb hb')
  obtain ⟨ηb,ηb'⟩ := lt_min_iff.mp both
  obtain ⟨inside,ordered,width,hw,widths⟩ := heights η ⟨hη,ηb⟩
  have available : ∀ j : Fin (n+1), Nonempty (SignedBrackets
      (fun u => W η j u * windowModel n L k q j η u) (-U) U (crossing (a j))) :=
    bands (show (η:ℝ) ∈ Set.Ioo 0 b' from ⟨hη,ηb'⟩)
  let B (j : Fin (n+1)) := (available j).some
  have small (j : Fin (n+1)) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < (B j).margin/2 :=
    (gt_mem_nhds (half_pos (B j).positive)).filter_mono nhdsWithin_le_nhds
  have positive : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,allj⟩ := (positive.and (eventually_all.mpr small)).exists
  obtain ⟨γ,hγ,hw'⟩ := exists_rat_btwn hw
  obtain ⟨K,hK,errors⟩ := widths γ ⟨hγ,hw'⟩
  obtain ⟨d,hd,scales⟩ := errors ε hε
  obtain ⟨τ,hτ,smallτ⟩ := exists_rat_btwn hd
  obtain ⟨R,c,G,one,roots,mon,deg,raw,nodes,inv,nz,degree,cap,est⟩ := scales τ ⟨hτ,smallτ⟩
  let Rr := R.map (Rat.castHom ℝ)
  let Gc := G.map CoefficientFields.gaussianRationals.subtype
  let P := fun t => imaginaryPeriod n s L η γ τ K t c (lift Rr) Gc
  let F := fun (j : ℕ) => normalizedPeriod n s L k q j η γ τ K c (lift Rr) Gc
  have witnesses (j : Fin (n+1)) : ∃ v : Fin (a j) → ℝ, Function.Injective v ∧ ∀ i,
      |v i|<U ∧ P (windowInput n j η (v i))=0 ∧ deriv P (windowInput n j η (v i))≠0 := by
    have hj : (j:ℕ)≤n := by have := j.isLt; omega
    have contain (i : Fin (a j)) {x : ℝ} (hx : x ∈ Set.Icc ((B j).left i) ((B j).right i)) : |x|<U :=
      abs_lt.mpr ⟨((B j).endpoints i).1.trans_le hx.1,hx.2.trans_lt ((B j).endpoints i).2.2.2⟩
    let H := fun u => W η j u*F j u
    have approx (i : Fin (a j)) (x : ℝ) (hx : x ∈ Set.Icc ((B j).left i) ((B j).right i)) :=
      est j hj x (contain i hx).le
    let B' := (B j).perturb (g := H)
      (fun i x hx => absolute_error ((approx i x hx).2.1.trans (allj j)))
      (fun i x hx => absolute_error ((approx i x hx).2.2.trans (allj j)))
    obtain ⟨v,inj,hv⟩ := B'.simple_zeros (fun i x hx =>
      ((sm η j).contDiffAt.mul (approx i x hx).1).continuousAt.continuousWithinAt)
    refine ⟨v,inj,?_⟩
    intro i
    obtain ⟨loc,root,slope⟩ := hv i
    have rad := contain i ⟨loc.1.le,loc.2.le⟩
    have unit : W η j (v i)≠0 := endMultiplier_ne _ _ _ _ _ hη _
    have zero : F j (v i)=0 := (mul_eq_zero.mp root).resolve_left unit
    have dz : deriv (F j) (v i)≠0 := by
      rw [show deriv H (v i) = _ from deriv_fun_mul ((sm η j).differentiable (by simp) _) (((est j hj (v i) rad.le).1).differentiableAt (by simp)),zero,mul_zero,zero_add] at slope
      exact right_ne_zero_of_mul slope
    let ρ := 2*Real.pi*residueScale n L k q (largestActive n j) τ
    have nonzero : ρ≠0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (residueScale_ne hτ.ne')
    change P (windowInput n j η (v i))/ρ=0 at zero
    change deriv (fun x => P (windowInput n j η x)/ρ) (v i) ≠ 0 at dz
    rw [deriv_div_const,window_derivative] at dz
    exact ⟨rad,(div_eq_zero_iff.mp zero).resolve_right nonzero,fun z => dz (by rw [z,mul_zero,zero_div])⟩
  choose v iv hv using witnesses
  let t := fun x : (j : Fin (n+1)) × Fin (a j) => windowInput n x.1 η (v x.1 x.2)
  refine ⟨η,γ,τ,K,R,c,G,by exact_mod_cast hη,by exact_mod_cast hγ,hK,⟨hτ,one⟩,mon,deg,raw,nodes,
    inv,nz,degree,cap,U,pos,roots,t,?_,?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ eqn
    have sep {i j : Fin (n+1)} (lt : i<j) (x : Fin (a i)) (y : Fin (a j)) :
        windowInput n i η (v i x) < windowInput n j η (v j y) :=
      ordered i j lt (Nat.le_of_lt_succ j.isLt) _ _ (by linarith [(hv i x).1]) (by linarith [(hv j y).1])
    rcases lt_trichotomy i j with less|rfl|more
    · exact ((sep less x y).ne eqn).elim
    · change windowInput n i η (v i x) = windowInput n i η (v i y) at eqn
      have w := (mul_pos hη (height_pos n i)).ne'
      have same := iv i (mul_left_cancel₀ w (add_left_cancel eqn))
      exact congrArg (Sigma.mk i) same
    · exact ((sep more y x).ne eqn.symm).elim
  · rintro ⟨j,i⟩
    obtain ⟨rad,root,slope⟩ := hv j i
    exact ⟨inside j (Nat.le_of_lt_succ j.isLt) _ (by linarith),root,slope,v j i,rad,rfl⟩
  · let g := fun (j : Fin (n+1)) => windowInput n j η
    have delta (j : Fin (n+1)) := mul_pos hη (height_pos n j)
    have pick (j : Fin (n+1)) : Nonempty (SignedBrackets P (g j (-U)) (g j U) (fun i => g j (v j i))) := by
      have hj := Nat.le_of_lt_succ j.isLt
      have up : StrictMono (g j) := fun x y lt => add_lt_add_right (mul_lt_mul_of_pos_left lt (delta j)) _
      have den : 2*Real.pi*residueScale n L k q (largestActive n j) τ≠0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (residueScale_ne hτ.ne')
      have regular : ContDiffOn ℝ 1 P (Set.Ioo (g j (-U)) (g j U)) :=
        contDiffOn_of_affine_rescaling (delta j) den (fun u hu => (est j hj u (abs_lt.mpr hu).le).1)
      exact signedBrackets_of_simple_zeros regular _ (up.injective.comp (iv j))
        (fun i => ⟨up (abs_lt.mp (hv j i).1).1,up (abs_lt.mp (hv j i).1).2⟩)
        (fun i => (hv j i).2.1) (fun i => (hv j i).2.2)
    have left : |(-U)|≤U+1 := by rw [abs_neg,abs_of_pos pos]; linarith
    have right : |U|≤U+1 := by rw [abs_of_pos pos]; linarith
    exact combine_window_brackets (fun j => ⟨(inside _ (Nat.le_of_lt_succ j.isLt) _ left).1.le,
      (inside _ (Nat.le_of_lt_succ j.isLt) _ right).2.le⟩)
      (fun i j lt => ordered i j lt (Nat.le_of_lt_succ j.isLt) _ _ right left) (fun j => (pick j).some)

end Waterdrop.Pencil
