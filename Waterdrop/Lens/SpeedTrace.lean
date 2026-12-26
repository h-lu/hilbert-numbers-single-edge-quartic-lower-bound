module

public import Waterdrop.Lens.SpeedPullback
public import Waterdrop.Lens.TraceInput
public import Waterdrop.Algebra.ProjectionDegrees

/-! The rational strictly positive base speed on the actual physical graph.
The gap constant is chosen after the radial coefficient. Its effect tends
uniformly to zero when the positive deformation parameter tends to zero. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.SpeedBarrier
open ChordExtension BottomTrace Polynomial Set Filter
open scoped Polynomial Topology

def quadraticFamily (U : Fin 3 → Plane) : Family := Projection.quadratic (U 0) (U 1) (U 2)

theorem read_quadratic (U : Fin 3 → Plane) (x y t : ℝ) :
    atInput x y t (quadraticFamily U)=form (point x y (U 0)) (point x y (U 1)) (point x y (U 2)) 1 t := by
  simp [quadraticFamily,Projection.quadratic,atInput,form]

/-- All polynomial speed coefficients converge to their undeformed values
at once, uniformly in the entire chord coordinate. -/
theorem deformed_blocks (m d : ℕ) (α : ℚ) (r E ν : ℕ) (ρ : ℝ) (N : ℕ) (U : Fin 3 → Plane) {ε : ℝ} (hp : 0<ε) :
    ∃ T > (0:ℝ), ∀ θ ∈ Ioo (0:ℝ) T, ∀ x ∈ Icc (-1:ℝ) 1, ∀ i,
      let z := (coordZ α).eval x
      let f := blockValue m r E ν ρ N U i x z
      |f (ordinate m d α θ z)-f (z^m)|<ε := by
  let z := fun q : ℝ×ℝ => (coordZ α).eval q.2
  let Y := fun q : ℝ×ℝ => ordinate m d α q.1 (z q)
  let f := fun i : Fin 3 => fun q : ℝ×ℝ => blockValue m r E ν ρ N U i q.2 (z q) (Y q)
  have cont (i : Fin 3) (x : ℝ) : ContinuousAt (f i) (0,x) := by
    have hz : ContinuousAt z (0,x) := (coordZ α).continuous.continuousAt.comp continuousAt_snd
    have hy : ContinuousAt Y (0,x) := (ordinate_germ m d α (z (0,x))).1.continuousAt.comp
      (f := fun q : ℝ×ℝ => (q.1,z q)) (continuousAt_fst.prodMk hz)
    have hU := (PlaneBounds.continuous_point (U i)).continuousAt.comp (hz.prodMk hy)
    dsimp only [f,blockValue,radial]
    split_ifs
    · exact hU
    · fun_prop
  have small : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ i : Fin 3, ∀ x ∈ Icc (-1:ℝ) 1, dist (f i (0,x)) (f i (θ,x))<ε :=
    Filter.eventually_all.mpr fun i => ((Metric.tendstoUniformlyOn_iff.mp
      (CompactBranch.uniform_slice (p := (0:ℝ)) (f := f i) isCompact_Icc (fun x _ => cont i x))) ε hp).filter_mono nhdsWithin_le_nhds
  obtain ⟨T,hT,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp small
  exact ⟨T,hT,fun θ hθ x hx i => by
    have h := small hθ i x hx
    change dist (f i (0,x)) (f i (θ,x))<ε at h
    rw [dist_comm,Real.dist_eq] at h
    simpa only [f,Y,z,ordinate_zero] using h⟩

/-- The positivity quantifiers cover the whole plane or the closed lens,
including its chord and vertices. All real inputs use the same speed. -/
structure PhysicalSpeed (p : Parameters) (r E : ℕ) (region : Region) (P : Fin 3 → ℚ[X]) (ε : ℝ) where
  blocks : Fin 3 → Plane
  cost : ∀ i, (blocks i).totalDegree≤r+(2-i.val)*E
  source : ∃ ρ : ℚ, 0<ρ ∧ ∃ (N : ℕ) (U : Fin 3 → Plane),
    blocks=extendedBlock p r E region.nu.toNat ρ N U ∧
    ∀ i, (U i).totalDegree≤r+(2-i.val)*E-1
  positive : ∀ x y t : ℝ,
    (region=.closedLens → x∈Icc (-1:ℝ) 1 ∧ bottomGraph p.m p.d p.α p.θ x≤y ∧ y≤0) →
    0<atInput x y t (quadraticFamily blocks)
  chord : ∀ x ∈ Icc (-1:ℝ) 1, ∀ t : ℝ, 0<atInput x 0 t (quadraticFamily blocks)
  close : ∀ x ∈ Icc (-1:ℝ) 1, ∀ t : ℝ, |t|≤1 →
    let g := bottomGraph p.m p.d p.α p.θ
    let f := fun u => atInput x (g x) u (quadraticFamily blocks) -
      form (((P 0).map (Rat.castHom ℝ)).eval x) (((P 1).map (Rat.castHom ℝ)).eval x)
        (((P 2).map (Rat.castHom ℝ)).eval x) 1 u
    DifferentiableAt ℝ f t ∧ max |f t| |deriv f t| < ε

private theorem quadratic_error (a b c : ℝ) {δ t : ℝ} (ha : |a|≤δ) (hb : |b|≤δ) (hc : |c|≤δ)
    (ht : |t|≤1) :
    let f := fun s => a+b*s+c*s^2
    DifferentiableAt ℝ f t ∧ max |f t| |deriv f t| ≤ 3*δ := by
  intro f
  have hd : HasDerivAt f (b+c*(2*t)) t := by
    convert (((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)).add ((hasDerivAt_pow 2 t).const_mul c)) using 1 <;> simp [f,Pi.add_def]
  have h₁ := (mul_le_of_le_one_right (abs_nonneg b) ht).trans hb
  have h₂ := (mul_le_of_le_one_right (abs_nonneg c) (pow_le_one₀ (abs_nonneg _) ht (n := 2))).trans hc
  have h₃ := (mul_le_of_le_one_right (abs_nonneg c) ht).trans hc
  refine ⟨hd.differentiableAt,max_le ?_ ?_⟩
  · have sum := (abs_add_le (a+b*t) (c*t^2)).trans (add_le_add (abs_add_le a (b*t)) (le_refl _))
    simp only [abs_mul,abs_pow] at sum
    dsimp [f]; linarith
  · rw [hd.deriv]
    have sum := abs_add_le b (c*(2*t))
    simp only [abs_mul,show |(2:ℝ)|=2 by norm_num] at sum
    linarith

theorem physical_speed {m r E : ℕ} (hm : 2 ≤ m) (hr : m≤r) (er : Even r) (region : Region)
    (fits : region.nu.toNat*m≤r) (d : ℕ) (P : Fin 3 → ℚ[X])
    (graphs : ∃ C > (0:ℝ), ∀ α : ℚ, 0<α → α≤1 → Nonempty (GraphSpeed m r E P α C))
    (nn : ∀ x u v : ℝ, 0≤form (((P 0).map (Rat.castHom ℝ)).eval x) (((P 1).map (Rat.castHom ℝ)).eval x)
      (((P 2).map (Rat.castHom ℝ)).eval x) u v) {ε : ℝ} (hp : 0<ε) :
    ∃ α₀ > (0:ℝ), ∀ α : ℚ, 0<α → (α:ℝ)<α₀ → ∃ T > (0:ℝ), ∀ θ : ℚ, 0<θ → (θ:ℝ)<T →
      Nonempty (PhysicalSpeed ⟨m,d,α,θ⟩ r E region P ε) := by
  obtain ⟨C,hC,chooseG⟩ := graphs
  let δ := ε/12
  have dp : 0<δ := by dsimp [δ]; positivity
  let k := r+2*E
  let W := (2+(2:ℝ)^(2*m))^k
  have wp : 0<W := by dsimp [W]; positivity
  refine ⟨min 1 (δ/C),lt_min zero_lt_one (div_pos dp hC),?_⟩
  intro α ha small
  have ap : 0<(α:ℝ) := by exact_mod_cast ha
  have ar := small.trans_le (min_le_left ..)
  have cap : α<1 := by exact_mod_cast ar
  obtain ⟨G⟩ := chooseG α ha cap.le
  have eα : C*(α:ℝ)^2<δ := by
    have h := (lt_div_iff₀ hC).mp (small.trans_le (min_le_right ..))
    nlinarith only [h,mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ap.le ar.le) hC.le]
  obtain ⟨ρ,rp,rs⟩ := exists_rat_btwn (div_pos dp wp)
  obtain ⟨N,hN,pos⟩ := base_positive hm hr er region P ha cap.le (by exact_mod_cast rp : 0<ρ) G nn
  have νp : 0<region.nu.toNat := by cases region <;> decide
  obtain ⟨T,hT,near⟩ := deformed_blocks m d α r E region.nu.toNat ρ N G.U dp
  obtain ⟨T',hT',geom⟩ := graph_geometry hm d ha cap
  refine ⟨min T T',lt_min hT hT',?_⟩
  intro θ ht smallθ
  let p : Parameters := ⟨m,d,α,θ⟩
  let g := bottomGraph m d α θ
  let U := extendedBlock p r E region.nu.toNat ρ N G.U
  have geometry := geom θ ht (smallθ.trans_le (min_le_right ..))
  have positive (x y t : ℝ) (domain : region=.closedLens → x∈Icc (-1:ℝ) 1 ∧ g x≤y) :
      0<atInput x y t (quadraticFamily U) := by
    rw [read_quadratic]
    apply pos d θ x y 1 t (by nlinarith [sq_nonneg t])
    intro lens
    obtain ⟨hx,below⟩ := domain lens
    have bottom := (geometry.1 x hx).2.2.2.1
    rw [point_z]
    apply bottom.trans
    change point x (g x) p.Y≤point x y p.Y
    rw [(eval_coordinates p x y).1,(eval_coordinates p x (g x)).1]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left below (scaleY_pos hm ha).le)
  refine ⟨⟨U,extended_degree p ρ N G.U G.cost (by dsimp [p]; omega) fits,
    ⟨ρ,by exact_mod_cast rp,N,G.U,rfl,G.cost⟩,fun x y t h => positive x y t (fun r => ⟨(h r).1,(h r).2.1⟩),?_,?_⟩⟩
  · intro x hx t
    apply positive x 0 t fun _ => ⟨hx,?_⟩
    rcases hx.1.eq_or_lt with e|l
    · rw [← e]; exact geometry.2.1.le
    rcases hx.2.eq_or_lt with e|u
    · rw [e]; exact geometry.2.2.1.le
    exact (geometry.2.2.2.2.1 x ⟨l,u⟩).le
  · intro x hx t win g' f
    let z := (coordZ α).eval x
    have zval : z=1+(α:ℝ)*x := by simp [z,coordZ]
    have absX := abs_le.mpr hx
    have modZ : |z|≤2 := by
      have h := abs_add_le (1:ℝ) ((α:ℝ)*x)
      rw [abs_one,abs_mul,abs_of_pos ap] at h
      rw [zval]; linarith [mul_le_of_le_one_right ap.le absX]
    have boundR : radial x (z^m)≤2+(2:ℝ)^(2*m) := by
      have h := pow_le_pow_left₀ (abs_nonneg _) modZ (2*m)
      rw [Nat.mul_comm 2 m,pow_mul,← abs_pow,sq_abs] at h
      have xx := pow_le_pow_left₀ (abs_nonneg _) absX 2
      rw [sq_abs,one_pow] at xx
      rw [Nat.mul_comm m 2] at h
      dsimp [radial]; linarith
    let e := fun i : Fin 3 => point x (g x) (U i)-((P i).map (Rat.castHom ℝ)).eval x
    have err (i : Fin 3) : |e i|≤3*δ := by
      have ed := near θ ⟨by exact_mod_cast ht,smallθ.trans_le (min_le_left ..)⟩ x hx i
      have eg := (G.close x absX i).trans_lt eα
      rw [← zval] at eg
      have budget : (r+(2-i.val)*E)/2≤k := by
        have h := Nat.mul_le_mul_right E (Nat.sub_le 2 i.val)
        dsimp [k]; omega
      have radBound : (ρ:ℝ)*radial x (z^m)^((r+(2-i.val)*E)/2)<δ :=
        (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by dsimp [radial]; positivity) boundR _).trans
          (pow_le_pow_right₀ (by linarith [pow_nonneg (by norm_num : (0:ℝ)≤2) (2*m)] : 1≤2+(2:ℝ)^(2*m)) budget)) rp.le).trans_lt ((lt_div_iff₀ wp).mp rs)
      let ref := blockValue m r E region.nu.toNat ρ N G.U i x z (z^m)
      have diff : |point x (g x) (U i)-ref|<δ := by
        change |point x (g x) (extendedBlock p _ _ _ _ _ _ i)-_|<_
        rw [point_extended,point_z,(geometry.1 x hx).2.1]
        exact ed
      have shift : |ref-point z (z^m) (G.U i)|≤δ := by
        dsimp only [ref,blockValue]
        split_ifs
        · simpa using dp.le
        · simp only [sub_self,zero_pow νp.ne',mul_zero,add_zero,add_sub_cancel_left]
          exact (abs_of_nonneg (mul_nonneg rp.le (pow_nonneg (by dsimp [radial]; positivity) _))).le.trans radBound.le
      have tri := abs_sub_le (point x (g x) (U i)) ref (((P i).map (Rat.castHom ℝ)).eval x)
      have mid := abs_sub_le ref (point z (z^m) (G.U i)) (((P i).map (Rat.castHom ℝ)).eval x)
      dsimp only [e]; linarith only [tri,mid,diff,shift,eg]
    have eqn : f=fun s => e 0+e 1*s+e 2*s^2 := by
      funext v
      dsimp only [f]
      rw [read_quadratic]
      dsimp only [form,e,g',g,p]
      ring
    rw [eqn]
    obtain ⟨smooth,bound⟩ := quadratic_error _ _ _ (err 0) (err 1) (err 2) win
    exact ⟨smooth,bound.trans_lt (by dsimp [δ]; linarith)⟩

end Waterdrop.Lens.SpeedBarrier
