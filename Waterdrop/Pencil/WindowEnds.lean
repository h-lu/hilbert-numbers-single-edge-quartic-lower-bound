module

public import Waterdrop.Pencil.DominantPeriod
public import Waterdrop.Pencil.Readout

/-! The second limit in Appendix B. Rescaling the zero and pole ends of
(4.2) yields the two readout polynomials in C¹ on compact real windows. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Complex Finset Filter
open scoped Topology

inductive ReadoutEnd | zero | pole deriving DecidableEq

def ReadoutEnd.window : ReadoutEnd → ℕ → ℕ
  | .zero, h => h
  | .pole, h => h+1

def ReadoutEnd.order (b : ReadoutEnd) (l d : ℕ) := if b = .zero then d else d+1-l

def centerSpacing (n h : ℕ) := center n (h+1)-center n h
private theorem centerSpacing_pos (n h : ℕ) : 0 < centerSpacing n h := sub_pos.mpr (center_mono n (Nat.lt_succ_self h))

/-- The real prefactors of Appendix B, including the nonconstant positive
(1+u²)^s in the pole-end multiplier. -/
def endMultiplier (b : ReadoutEnd) (n h l d : ℕ) (η u : ℝ) : ℝ :=
  let Δ := centerSpacing n h
  let δ := η*height n (b.window h)
  let s := d+1-l
  match b with
  | .zero => -(Δ^l*(-Δ)^s / (4^(d-l)*δ^d))
  | .pole => -(Δ^l*δ^s*(1+u^2)^s / (4^(d-l)*Δ^d))

def endRescaling (b : ReadoutEnd) (n L k q h : ℕ) (η u : ℝ) : ℂ :=
  let l := residueOrder n L k h
  let d := ResidueScales.d q h (multiplicity n L k)
  (endMultiplier b n h l d η u:ℂ)*residueModel n L k q h η (windowInput n (b.window h) η u)

private theorem platform_eq (n j : ℕ) (η : ℝ) :
    platform n η j = (center n j:ℂ)+(η:ℂ)*(height n j:ℂ)*I := by
  apply Complex.ext <;> simp [platform]

private theorem end_difference (n j : ℕ) (η u : ℝ) :
    (windowInput n j η u:ℂ)-platform n η j = ((η*height n j:ℝ):ℂ)*((u:ℂ)-I) := by
  rw [platform_eq]
  simp only [windowInput,ofReal_add,ofReal_mul]
  ring

private def endKernel (b : ReadoutEnd) (n h l d : ℕ) (η u : ℝ) : ℂ :=
  let Δ := (centerSpacing n h:ℂ)
  let z := platform n η (h+1)-platform n η h
  let t := (windowInput n (b.window h) η u:ℂ)
  let s := d+1-l
  match b with
  | .zero => ((u:ℂ)-I)^d * (Δ/z)^l * ((-Δ)/(t-platform n η (h+1)))^s
  | .pole => ((u:ℂ)+I)^s * (Δ/z)^l * ((t-platform n η h)/Δ)^d

private theorem endRescaling_eq {n L k q h : ℕ} (active : h+1 ∉ Allocation.marked n)
    (b : ReadoutEnd) {η : ℝ} (pos : 0<η) (u : ℝ) :
    endRescaling b n L k q h η u =
      endKernel b n h (residueOrder n L k h) (ResidueScales.d q h (multiplicity n L k)) η u := by
  let l := residueOrder n L k h
  let d := ResidueScales.d q h (multiplicity n L k)
  let s := d+1-l
  let Δ := (centerSpacing n h:ℂ)
  have hΔ : Δ ≠ 0 := ofReal_ne_zero.mpr (centerSpacing_pos n h).ne'
  have gap : platform n η (h+1) - platform n η h ≠ 0 := sub_ne_zero.mpr (platform_ne_next n h η).symm
  have nd : (u:ℂ)-I ≠ 0 := sub_ne_zero.mpr (fun eq => by simpa using congrArg im eq)
  have m : (1+(u:ℂ)^2) = ((u:ℂ)+I)*((u:ℂ)-I) := by linear_combination I_sq
  cases b with
  | zero =>
    let t := (windowInput n h η u:ℂ)
    have nt : t-platform n η (h+1)≠0 := sub_ne_zero.mpr (real_ne_platform pos _ _ _)
    simp only [endRescaling,endMultiplier,endKernel,ReadoutEnd.window,residueModel,nodeSign,active,
      ite_false,ofReal_ofNat,ofReal_neg,ofReal_div,ofReal_mul,ofReal_pow]
    change -(Δ^l*(-Δ)^s / (4^(d-l)*((η:ℂ)*(height n h:ℂ))^d)) *
      -(4^(d-l)*(t-platform n η h)^d / ((platform n η (h+1)-platform n η h)^l*(t-platform n η (h+1))^s)) =
      ((u:ℂ)-I)^d*(Δ/(platform n η (h+1)-platform n η h))^l*((-Δ)/(t-platform n η (h+1)))^s
    rw [show t-platform n η h = _ from end_difference n h η u,ofReal_mul]
    simp only [mul_pow,div_pow]
    field_simp [ofReal_ne_zero.mpr pos.ne',ofReal_ne_zero.mpr (height_pos n h).ne',nt,gap]
  | pole =>
    let t := (windowInput n (h+1) η u:ℂ)
    simp only [endRescaling,endMultiplier,endKernel,ReadoutEnd.window,residueModel,nodeSign,active,
      ite_false,ofReal_ofNat,ofReal_neg,ofReal_div,ofReal_mul,ofReal_pow,ofReal_add,ofReal_one]
    change -(Δ^l*((η:ℂ)*(height n (h+1):ℂ))^s*(1+(u:ℂ)^2)^s / (4^(d-l)*Δ^d)) *
      -(4^(d-l)*(t-platform n η h)^d / ((platform n η (h+1)-platform n η h)^l*(t-platform n η (h+1))^s)) =
      ((u:ℂ)+I)^s*(Δ/(platform n η (h+1)-platform n η h))^l*((t-platform n η h)/Δ)^d
    rw [show t-platform n η (h+1) = _ from end_difference n (h+1) η u,ofReal_mul,m]
    simp only [mul_pow,div_pow]
    field_simp [ofReal_ne_zero.mpr pos.ne',ofReal_ne_zero.mpr (height_pos n (h+1)).ne',nd,gap,hΔ]

private theorem endKernel_zero (b : ReadoutEnd) (n h l d : ℕ) (u : ℝ) :
    endKernel b n h l d 0 u = (match b with
      | .zero => ((u:ℂ)-I)^d
      | .pole => ((u:ℂ)+I)^(d+1-l)) := by
  have gap : (center n (h+1):ℂ)-(center n h:ℂ) ≠ 0 := by exact_mod_cast (centerSpacing_pos n h).ne'
  have rev : (center n h:ℂ)-(center n (h+1):ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast
    (center_mono n (Nat.lt_succ_self h)).ne)
  cases b <;> simp only [endKernel,ReadoutEnd.window,centerSpacing,platform_eq,windowInput,ofReal_zero,
    zero_mul,add_zero,ofReal_sub,div_self gap,one_pow,mul_one,neg_sub,div_self rev]

private theorem endKernel_smooth (b : ReadoutEnd) (n h l d : ℕ) (u : ℝ) :
    ContDiffAt ℝ 1 (fun x : ℝ × ℝ => endKernel b n h l d x.1 x.2) (0,u) := by
  let z := fun x : ℝ × ℝ => platform n x.1 (h+1)-platform n x.1 h
  let t := fun x : ℝ × ℝ => (windowInput n (b.window h) x.1 x.2:ℂ)
  have p (i : ℕ) : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => platform n x.1 i) (0,u) := by
    simp only [platform_eq]
    have param : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => (x.1:ℂ)) (0,u) :=
      (ofRealCLM.contDiff.comp contDiff_fst).contDiffAt
    fun_prop
  have td : ContDiffAt ℝ 1 t (0,u) := by
    apply ofRealCLM.contDiff.contDiffAt.comp
    exact contDiffAt_const.add ((contDiffAt_fst.mul contDiffAt_const).mul contDiffAt_snd)
  have Δ := (centerSpacing_pos n h).ne'
  have nonzero : z (0,u) ≠ 0 := sub_ne_zero.mpr (platform_ne_next n h 0).symm
  have first : ContDiffAt ℝ 1 (fun x => (centerSpacing n h:ℂ)/(z x)) (0,u) := by
    simp only [div_eq_mul_inv]; exact contDiffAt_const.mul (((p _).sub (p _)).inv nonzero)
  have var : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => (x.2:ℂ)) (0,u) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffAt
  cases b with
  | zero =>
    have reg : (windowInput n h 0 u:ℂ)-platform n 0 (h+1) ≠ 0 := by
      simp [windowInput,platform_eq,sub_ne_zero,ne_of_lt (center_mono n (Nat.lt_succ_self h))]
    apply (((var.sub contDiffAt_const).pow d).mul (first.pow l)).mul
    apply ContDiffAt.pow
    simp only [div_eq_mul_inv]
    exact contDiffAt_const.mul ((td.sub (p _)).inv reg)
  | pole =>
    exact (((var.add contDiffAt_const).pow _).mul (first.pow _)).mul (((td.sub (p _)).div_const _).pow _)

/-- The normalized real models converge, with their ordinary u-derivatives,
to Re(u+i)^a at both ends. For the zero end this uses conjugation. -/
theorem uniform_end_readout {n L k q h : ℕ} (active : h+1 ∉ Allocation.marked n) (b : ReadoutEnd)
    {K : Set ℝ} (compact : IsCompact K) :
    let l := residueOrder n L k h
    let d := ResidueScales.d q h (multiplicity n L k)
    let f := fun η u => (endRescaling b n L k q h η u).re
    let g := readout (b.order l d)
    TendstoUniformlyOn f g (𝓝[>] (0:ℝ)) K ∧
      TendstoUniformlyOn (fun η => deriv (f η)) (deriv g) (𝓝[>] (0:ℝ)) K := by
  let l := residueOrder n L k h
  let d := ResidueScales.d q h (multiplicity n L k)
  let F := fun x : ℝ × ℝ => endKernel b n h l d x.1 x.2
  have limit (u : ℝ) : WindowLimit (endRescaling b n L k q h) (fun x => F (0,x)) u := by
    apply (WindowLimit.of_smooth (endKernel_smooth b n h l d u)).congr
    filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0))] with x ht
    exact (endRescaling_eq active b ht x.2).symm
  have eqn : (fun x => (F (0,x)).re) = readout (b.order l d) := by
    funext u
    cases b <;> simp [F,endKernel_zero,ReadoutEnd.order,conjugate_readout,readout]
  dsimp only
  rw [← eqn]
  exact WindowLimit.uniform_real compact fun u _ => limit u

/-- Marked labels are isolated, and the two endpoint labels are active. -/
def windowEnd (n j : ℕ) : ReadoutEnd :=
  if j<n ∧ j+1 ∉ Allocation.marked n then .zero else .pole

theorem windowEnd_index {n j : ℕ} (hn : 0<n) (hj : j≤n) :
    (windowEnd n j).window (largestActive n j) = j := by
  let h := largestActive n j
  obtain ⟨idx,act,le⟩ := mem_filter.mp (largestActive_mem hn j)
  change h≤j at le
  by_cases own : j<n ∧ j+1 ∉ Allocation.marked n
  · have mem : j ∈ activeLabels n j := mem_filter.mpr ⟨mem_range.mpr own.1,own.2,le_rfl⟩
    have ge : j≤h := le_sup (f := id) mem
    exact (show (windowEnd n j).window h = j by simpa [windowEnd,own,ReadoutEnd.window] using le_antisymm le ge)
  · have small : h<j := lt_of_le_of_ne le (fun eqn => own (eqn ▸ ⟨mem_range.mp idx,act⟩))
    have prev : j ∉ Allocation.marked n := by
      intro mark
      obtain ⟨bound,cond⟩ := List.mem_filter.mp mark
      have jb := List.mem_range.mp bound
      have a := of_decide_eq_true cond
      have next : j+1 ∈ Allocation.marked n := by by_contra missing; exact own ⟨jb,missing⟩
      have b := of_decide_eq_true (List.mem_filter.mp next).2
      omega
    have last : j-1 ∈ activeLabels n j :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [show j-1+1=j by omega],by omega⟩
    have lower : j-1≤h := le_sup (f := id) last
    simp [windowEnd,own,ReadoutEnd.window,show largestActive n j+1=j by change h+1=j; omega]

def windowOrder (n L k q j : ℕ) :=
  let h := largestActive n j
  (windowEnd n j).order (residueOrder n L k h) (ResidueScales.d q h (multiplicity n L k))

theorem windowOrder_pos {n L k q : ℕ} (hn : 0<n) (j : ℕ)
    (budget : (∑ i ∈ range n, multiplicity n L k i) ≤ q) : 0<windowOrder n L k q j := by
  let h := largestActive n j
  have hh : h<n := mem_range.mp (mem_filter.mp (largestActive_mem hn j)).1
  have gap := scaleGap_pos hh budget
  rw [scaleGap_eq hh budget] at gap
  dsimp only [h] at gap
  cases e : windowEnd n j <;> simp only [windowOrder,ReadoutEnd.order,e,ite_true,
    reduceCtorEq,ite_false] <;> omega

theorem endMultiplier_smooth (b : ReadoutEnd) (n h l d : ℕ) (η : ℝ) :
    ContDiff ℝ 1 (endMultiplier b n h l d η) := by
  cases b <;> unfold endMultiplier <;> fun_prop

theorem endMultiplier_ne (b : ReadoutEnd) (n h l d : ℕ) {η : ℝ} (pos : 0<η) (u : ℝ) :
    endMultiplier b n h l d η u ≠ 0 := by
  have gs := centerSpacing_pos n h
  have w (j : ℕ) := (mul_pos pos (height_pos n j)).ne'
  have nu : 1+u^2≠0 := by positivity
  cases b <;> simp [endMultiplier,ReadoutEnd.window,gs.ne',w,nu]

end Waterdrop.Pencil
