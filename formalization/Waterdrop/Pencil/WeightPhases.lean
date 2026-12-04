module

public import Waterdrop.Pencil.Projection
public import Waterdrop.Algebra.NodalDerivative

/-! The nonzero factors in the signed weights of Appendix A.2. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Finset Complex Filter HermiteJet ResidueWeights
open scoped Polynomial Topology

theorem nodeSign_ne (n i : ℕ) : nodeSign n i ≠ 0 := by unfold nodeSign; split <;> norm_num

theorem fixedNode_tendsto_zero {n h : ℕ} (hh : h<n) :
    Tendsto (fun τ => fixedNode n τ h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have lim : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa [fixedNode,SeparatedMoments.node,zero_pow (by omega : n-h ≠ 0)] using
    (lim.pow (n-h)).const_mul (nodeSign n (h+1))

private theorem step_ratio {n h i : ℕ} (hh : h<n) (hi : i<n) :
    Tendsto (fun τ => fixedNode n τ h / (fixedNode n τ h - fixedNode n τ i))
      (𝓝[>] 0) (𝓝 (if i<h then (1:ℝ) else 0)) := by
  let a := fixedNode n
  have nz : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ j, a τ j ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))] with τ (ht : 0<τ) ho
    exact (fixedNode_distinct n ⟨ht,ho⟩).2
  rcases lt_trichotomy i h with lt|rfl|gt
  · rw [ite_eq_left lt]
    have ratio := SeparatedMoments.node_separation (c := fun j => nodeSign n (j+1))
      (fun j _ => nodeSign_ne n _) lt hh
    have lim : Tendsto (fun τ => (1-a τ i/a τ h)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa [a,fixedNode] using (tendsto_const_nhds (x := (1:ℝ)) |>.sub ratio).inv₀
        (by norm_num : (1:ℝ)-0 ≠ 0)
    apply lim.congr'
    filter_upwards [nz] with τ hn
    change (1-a τ i/a τ h)⁻¹ = a τ h/(a τ h-a τ i)
    rw [← div_self (hn h),← sub_div,inv_div]
  · simp
  · rw [ite_eq_right gt.not_gt]
    have ratio := SeparatedMoments.node_separation (c := fun j => nodeSign n (j+1))
      (fun j _ => nodeSign_ne n _) gt hi
    have lim : Tendsto (fun τ => (a τ h/a τ i)/(a τ h/a τ i-1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [a,fixedNode,Pi.div_def] using ratio.div (ratio.sub_const 1) (by norm_num : (0:ℝ)-1 ≠ 0)
    apply lim.congr'
    filter_upwards [nz] with τ hn
    change (a τ h/a τ i)/(a τ h/a τ i-1) = a τ h/(a τ h-a τ i)
    rw [← div_self (hn i),← sub_div,div_div_div_cancel_right₀ (hn i)]

private theorem imaginary_cleared (J : Finset ℕ) (a : ℕ → ℝ) (Δ : ℕ → ℂ) (z : ℂ) (T : ℂ[X]) :
    imag (cleared J (fun i => (a i : ℂ)) Δ z T) =
      cleared J a (fun i => (Δ i).im) z.im (imag T) := by
  apply Polynomial.funext
  intro x
  simp only [eval_imag,cleared,eval_add,eval_mul,eval_C,eval_X,eval_finsetSum,← lift_nodal,eval_lift,
    Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.im_sum,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,zero_add,add_zero]

/-- Exact regular contribution at a marked node, including the polynomial tail. -/
theorem marked_derivative_formula {n s h : ℕ} (η γ : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (hm : h ∈ markedNodes n) :
    let a := fixedNode n τ
    ((fixedPoly n s η γ τ).derivative.eval (a h : ℂ)).im / (nodal (range n) a).derivative.eval (a h) =
      (platform n η 0).im + ((tailPoly s γ).eval (a h : ℂ)).im +
      ∑ i ∈ range n, (jump (platform n η) i).im * (a h/(a h-a i)) := by
  let a := fixedNode n τ
  have form : imag (fixedPoly n s η γ τ) =
      cleared (range n) a (fun i => (jump (platform n η) i).im) (platform n η 0).im (imag (tailPoly s γ)) := by
    rw [← imaginary_cleared]
    simp [fixedPoly,pencilPoly,a,fixedNode,SeparatedMoments.node]
  obtain ⟨hn,hmark⟩ := mem_filter.mp hm
  have zeroJump : (jump (platform n η) h).im = 0 := by
    simp [jump,platform,height,hmark]
  dsimp only
  rw [← eval_imag,← derivative_imag,form,cleared_derivative_ratio (fixedNode_distinct n hτ).1 _ _ _ hn zeroJump,
    eval_imag]

/-- At a marked node the regular imaginary part tends to η b_(h-1) in
the paper's one-based indexing. The derivative is that of the actual F. -/
theorem marked_derivative_limit {n s h : ℕ} (η γ : ℝ) (hm : h ∈ markedNodes n) :
    Tendsto (fun τ => ((fixedPoly n s η γ τ).derivative.eval (fixedNode n τ h : ℂ)).im /
      (nodal (range n) (fixedNode n τ)).derivative.eval (fixedNode n τ h))
      (𝓝[>] 0) (𝓝 (η * height n h)) := by
  have hh := mem_range.mp (mem_filter.mp hm).1
  have tl : Tendsto (fun τ => ((tailPoly s γ).eval (fixedNode n τ h : ℂ)).im) (𝓝[>] 0) (𝓝 0) := by
    have f : Continuous (fun x : ℝ => ((tailPoly s γ).eval (x:ℂ)).im) := by
      simp only [tailPoly,eval_mul,eval_sub,eval_one,eval_pow,eval_X,eval_C]
      fun_prop
    simpa [tailPoly,Function.comp_def] using f.continuousAt.tendsto.comp (fixedNode_tendsto_zero hh)
  have limits := tendsto_finsetSum (range n) (fun i hi => (step_ratio hh (mem_range.mp hi)).const_mul
    ((jump (platform n η) i).im))
  have eq : (∑ i ∈ range n, (jump (platform n η) i).im * (if i<h then 1 else 0)) =
      (platform n η h).im-(platform n η 0).im := by
    simp only [mul_ite,mul_one,mul_zero,← sum_filter]
    have fil : (range n).filter (·<h) = range h := by ext i; simp only [mem_filter,mem_range]; omega
    rw [fil]
    exact sum_range_sub (fun i => (platform n η i).im) h
  have l := ((tendsto_const_nhds (x := (platform n η 0).im)).add tl).add limits
  simp only [eq,add_zero] at l
  rw [show (platform n η 0).im+((platform n η h).im-(platform n η 0).im) = η*height n h by dsimp [platform]; ring] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))] with τ (ht : 0<τ) ho
  exact (marked_derivative_formula η γ ⟨ht,ho⟩ hm).symm

/-- The imaginary polynomial of (x+iyt)^L has nonzero slope at t=0.
Its finitely many nonzero zeros can all be excluded by one neighborhood. -/
theorem inverse_phase_ne {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) {L : ℕ} (hL : 0<L) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (((x:ℂ)+(t*y:ℝ)*I)⁻¹^L).im ≠ 0 := by
  let p : ℂ[X] := (C (x:ℂ) + C ((y:ℂ)*I)*X)^L
  have slope : (imag p).derivative.eval 0 = L*x^(L-1)*y := by
    rw [derivative_imag,eval_imag]
    simp [p,derivative_pow,derivative_add,derivative_mul,← Complex.ofReal_pow,Complex.mul_im,Complex.mul_re]
  have pn : imag p ≠ 0 := by
    intro zero
    rw [zero] at slope
    simp only [derivative_zero,eval_zero] at slope
    exact (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hL.ne') (pow_ne_zero _ hx)) hy) slope.symm
  let bad := (imag p).roots.toFinset.erase 0
  have away : (bad : Set ℝ)ᶜ ∈ 𝓝 0 := bad.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [bad])
  filter_upwards [mem_nhdsWithin_of_mem_nhds away,self_mem_nhdsWithin] with t ht (pos : 0<t)
  have val : (imag p).eval t ≠ 0 := fun zero => ht (mem_erase.mpr ⟨pos.ne',
    Multiset.mem_toFinset.mpr ((mem_roots pn).mpr zero)⟩)
  let z : ℂ := (x:ℂ)+(t*y:ℝ)*I
  have hp : (z^L).im ≠ 0 := by
    simpa [p,z,mul_comm,mul_left_comm,mul_assoc] using val
  have nonzero : z^L ≠ 0 := fun eq => hp (by rw [eq]; rfl)
  change (z⁻¹^L).im ≠ 0
  rw [inv_pow,Complex.inv_im]
  exact div_ne_zero (neg_ne_zero.mpr hp) (Complex.normSq_pos.mpr nonzero).ne'

theorem active_phases {L : ℕ} (hL : 0<L) (n : ℕ) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i ∈ range n, i ∉ markedNodes n →
      (((jump (platform n η) i)⁻¹)^L).im ≠ 0 := by
  apply (range n).eventually_all.mpr
  intro i hi
  by_cases hm : i ∈ markedNodes n
  · exact .of_forall (fun _ h => (h hm).elim)
  have active : i+1 ∉ Allocation.marked n := fun h => hm (mem_filter.mpr ⟨hi,h⟩)
  have dy : height n (i+1)-height n i ≠ 0 := by
    rw [height,ite_eq_right active]
    linarith [height_pos n i]
  have dx : center n (i+1)-center n i ≠ 0 := sub_ne_zero.mpr ((center_mono n) (Nat.lt_succ_self i)).ne'
  filter_upwards [inverse_phase_ne dx dy hL] with η he _
  have delta : jump (platform n η) i =
      ((center n (i+1)-center n i : ℝ) : ℂ) + ((η*(height n (i+1)-height n i) : ℝ) :ℂ)*I := by
    apply Complex.ext <;> simp [jump,platform,Complex.mul_re,Complex.mul_im]
    ring
  rwa [delta]

end Waterdrop.Pencil
