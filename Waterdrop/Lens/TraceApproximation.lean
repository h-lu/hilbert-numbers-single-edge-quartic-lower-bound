module

public import Waterdrop.Lens.TraceLimit
public import Waterdrop.Algebra.ShortArcJets

/-! Approximation on the actual physical bottom. The tolerance is prescribed
before α, then all smaller rational θ work at that α. Finite coefficient
families may have different spatial budgets. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.BottomTrace
open ChordExtension Set Filter Polynomial
open scoped Polynomial Topology

def combination {ι : Type*} [Fintype ι] (w : ι → ℚ) (F : ι → Plane × Plane) : Plane × Plane :=
  (∑ i, scale (w i) (F i).1, ∑ i, scale (w i) (F i).2)

theorem degree_combination {ι : Type*} [Fintype ι] (w : ι → ℚ) (F : ι → Plane × Plane) {P : ℕ}
    (bounds : ∀ i, (F i).1.totalDegree ≤ P ∧ (F i).2.totalDegree ≤ P) :
    (combination w F).1.totalDegree ≤ P ∧ (combination w F).2.totalDegree ≤ P :=
  ⟨MvPolynomial.totalDegree_finsetSum_le (fun i _ => (degree_scale ..).trans (bounds i).1),
    MvPolynomial.totalDegree_finsetSum_le (fun i _ => (degree_scale ..).trans (bounds i).2)⟩

theorem read_combination {ι : Type*} [Fintype ι] (p : Parameters) (w : ι → ℚ)
    (F : ι → Plane × Plane) (x : ℝ) : read p (combination w F) x = ∑ i, (w i:ℝ)*read p (F i) x := by
  simp only [read,combination,map_sum,point_scale,Finset.sum_mul,mul_add,← Finset.sum_add_distrib,mul_assoc]

/-- Uniform approximation by rational plane forms on the parameterized
physical graph at a specified spatial degree and tolerance. -/
def BlockApproximation (m d P : ℕ) (target : ℚ[X]) (ε : ℝ) : Prop :=
  ∃ α₀ > (0:ℝ), ∀ α : ℚ, 0<α → (α:ℝ)<α₀ → ∃ θ₀ > (0:ℝ), ∀ θ : ℚ, 0<θ → (θ:ℝ)<θ₀ →
    ∃ F : Plane × Plane, F.1.totalDegree ≤ P ∧ F.2.totalDegree ≤ P ∧ ∀ x ∈ Icc (-1:ℝ) 1,
      |read ⟨m,d,α,θ⟩ F x-(target.map (Rat.castHom ℝ)).eval x| < ε

/-- Lemma D.1 with rational target and rational physical dx, dy
coefficients, bounded separately by P. The short-arc tolerance is
uniform in x on the closed bottom. -/
theorem approximate_block {m d P : ℕ} (hm : 2≤m) (hp : m≤P+1) (hd : 0<d)
    (target : ℚ[X]) (degree : target.natDegree < (TracePowers.indices m d P).card)
    {ε : ℝ} (hε : 0<ε) : BlockApproximation m d P target ε := by
  classical
  let I := TracePowers.indices m d P
  let enum := I.equivFin.symm
  let e := fun i : Fin I.card => TracePowers.exponent m (enum i)
  have inj : Function.Injective e := TracePowers.exponent_injective.comp enum.injective
  choose s cost valid expEq using fun i : Fin I.card => exists_slot hm hp hd (enum i)
  obtain ⟨C,hC,approx⟩ := ShortArcJets.approximation_rate e inj target degree
  refine ⟨min 1 ((ε/2)/C),lt_min zero_lt_one (div_pos (half_pos hε) hC),?_⟩
  intro α hα small
  have ar : (0:ℝ)<α := by exact_mod_cast hα
  have a1 : (α:ℝ)<1 := small.trans_le (min_le_left ..)
  have hα' : α<1 := by exact_mod_cast a1
  obtain ⟨w,bound⟩ := approx α hα hα'.le
  change target.natDegree < I.card at degree
  have costErr : C*(α:ℝ)^(I.card-target.natDegree) < ε/2 := by
    have h := pow_le_pow_of_le_one ar.le a1.le (by omega : 1≤I.card-target.natDegree)
    rw [pow_one] at h
    exact (mul_le_mul_of_nonneg_left h hC.le).trans_lt (by
      rw [mul_comm]; exact (lt_div_iff₀ hC).mp (small.trans_le (min_le_right ..)))
  let f := fun q : ℝ × ℝ => ∑ i, (w i:ℝ)*arcModel m d α (s i) q
  have lim := CompactBranch.uniform_slice (f := f) (p := (0:ℝ)) (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    (by
      intro x _
      have cont (i : Fin I.card) := arcModel_continuousAt m d α (s i) x
      dsimp only [f]
      fun_prop)
  have near := (Metric.tendstoUniformlyOn_iff.mp lim (ε/2) (half_pos hε)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  obtain ⟨T,hT,close⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp near
  obtain ⟨U,hU,exactRead⟩ := exact_on_arc hm d hα hα'
  refine ⟨min T U,lt_min hT hU,?_⟩
  intro θ ht small'
  let p := Parameters.mk m d α θ
  let F := fun i => pull p (components p (s i))
  have bounds (i : Fin I.card) := degree_pull p ((degree_components p (s i)).1.trans (cost i))
    ((degree_components p (s i)).2.trans (cost i))
  obtain ⟨da,db⟩ := degree_combination w F bounds
  refine ⟨combination w F,da,db,?_⟩
  intro x hx
  have realRead : read p (combination w F) x = f (θ,x) := by
    rw [read_combination]
    exact Finset.sum_congr rfl fun i _ => congrArg ((w i:ℝ)*·)
      (exactRead θ ht (small'.trans_le (min_le_right ..)) _ (valid i) x hx)
  have base : f (0,x) = ∑ i, (w i:ℝ)*(1+α*x)^(e i) := by
    dsimp only [f]
    simp only [arcModel_zero (by omega : 0<m),expEq,coordZ,eval_add,eval_one,eval_mul,eval_C,eval_X,e]
  have a := close (show (θ:ℝ) ∈ Ioo (0:ℝ) T from ⟨by exact_mod_cast ht,small'.trans_le (min_le_left ..)⟩) x hx
  have b := (bound x hx).trans_lt costErr
  rw [show (Parameters.mk m d α θ) = p from rfl,realRead]
  change dist (f (0,x)) (f (θ,x)) < ε/2 at a
  rw [← base] at b
  have a' := (dist_comm (f (θ,x)) (f (0,x))).trans_lt a
  have b' : dist (f (0,x)) ((target.map (Rat.castHom ℝ)).eval x) < ε/2 := b
  simpa only [Real.dist_eq,add_halves] using (dist_triangle (f (θ,x)) (f (0,x)) _).trans_lt (add_lt_add a' b')

/-- Real target version of Lemma D.1. Density of rational coefficients is
used only to choose a target for the rational physical construction. -/
theorem approximate_real_block {m d P : ℕ} (hm : 2≤m) (hp : m≤P+1) (hd : 0<d)
    (target : ℝ[X]) (degree : target.natDegree < (TracePowers.indices m d P).card)
    {ε : ℝ} (hε : 0<ε) :
    ∃ α₀ > (0:ℝ), ∀ α : ℚ, 0<α → (α:ℝ)<α₀ → ∃ θ₀ > (0:ℝ), ∀ θ : ℚ, 0<θ → (θ:ℝ)<θ₀ →
      ∃ F : Plane × Plane, F.1.totalDegree ≤ P ∧ F.2.totalDegree ≤ P ∧ ∀ x ∈ Icc (-1:ℝ) 1,
        |read ⟨m,d,α,θ⟩ F x-target.eval x| < ε := by
  let N := (TracePowers.indices m d P).card
  change target.natDegree<N at degree
  have np : 0<N := by omega
  let u := fun i : Fin N => target.coeff i
  obtain ⟨Q,dQ,close⟩ := ChordKernel.rational_near np u (half_pos hε)
  have degQ : Q.natDegree<N := by
    by_cases zero : Q=0
    · simpa [zero] using np
    · exact (natDegree_lt_iff_degree_lt zero).mpr dQ
  obtain ⟨a,ha,good⟩ := approximate_block hm hp hd Q degQ (half_pos hε)
  refine ⟨a,ha,?_⟩
  intro α pos small
  obtain ⟨b,hb,good'⟩ := good α pos small
  refine ⟨b,hb,?_⟩
  intro θ ht small'
  obtain ⟨F,l,r,approx⟩ := good' θ ht small'
  refine ⟨F,l,r,?_⟩
  intro x hx
  have profile : (ChordKernel.profilePolynomial u).eval x=target.eval x := by
    rw [target.eval_eq_sum_range' degree]
    simp only [ChordKernel.profilePolynomial,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,u]
    exact Fin.sum_univ_eq_sum_range (fun i => target.coeff i*x^i) N
  have err := close x hx
  rw [profile] at err
  exact (abs_sub_le _ ((Q.map (Rat.castHom ℝ)).eval x) _).trans_lt
    ((add_lt_add_of_lt_of_le (approx x hx) err).trans_eq (add_halves ε))

private theorem common_bound {ι : Type*} [Finite ι] (b : ι → ℝ) (pos : ∀ i, 0<b i) :
    ∃ c > (0:ℝ), ∀ i, c<b i := by
  have sm (i : ι) : ∀ᶠ c : ℝ in 𝓝[>] 0, c<b i := (gt_mem_nhds (pos i)).filter_mono nhdsWithin_le_nhds
  have gt : ∀ᶠ c : ℝ in 𝓝[>] 0, 0<c := self_mem_nhdsWithin
  exact (gt.and (eventually_all.mpr sm)).exists

/-- Both positivity classes, any finite set of rational target blocks,
one α and one θ for every block, using the signed ledger's T_d(P). -/
theorem approximate_blocks {ι : Type*} [Finite ι] {m : ℕ} (hm : 2≤m) (r : Region)
    (P : ι → ℕ) (hp : ∀ i, m≤P i+1) (target : ι → ℚ[X])
    (degree : ∀ i, ((target i).natDegree:ℤ) < Allocation.traceBudget m r (P i))
    {ε : ℝ} (hε : 0<ε) :
    ∃ α₀ > (0:ℝ), ∀ α : ℚ, 0<α → (α:ℝ)<α₀ → ∃ θ₀ > (0:ℝ), ∀ θ : ℚ, 0<θ → (θ:ℝ)<θ₀ →
      let d := ((m:ℤ)+1-r.nu).toNat
      ∃ F : ι → Plane × Plane, ∀ i, (F i).1.totalDegree ≤ P i ∧ (F i).2.totalDegree ≤ P i ∧
        ∀ x ∈ Icc (-1:ℝ) 1, |read ⟨m,d,α,θ⟩ (F i) x-((target i).map (Rat.castHom ℝ)).eval x| < ε := by
  let d := ((m:ℤ)+1-r.nu).toNat
  have dp : 0<d := by cases r <;> dsimp [d,Region.nu] <;> omega
  have deg (i : ι) : (target i).natDegree < (TracePowers.indices m d (P i)).card := by
    have h := degree i
    rw [← TracePowers.card_eq_traceBudget hm (hp i)] at h
    exact_mod_cast h
  choose A hA okA using fun i => approximate_block hm (hp i) dp (target i) (deg i) hε
  obtain ⟨A₀,hA₀,allA⟩ := common_bound A hA
  refine ⟨A₀,hA₀,?_⟩
  intro α ha small
  choose T hT okT using fun i => okA i α ha (small.trans (allA i))
  obtain ⟨T₀,hT₀,allT⟩ := common_bound T hT
  refine ⟨T₀,hT₀,?_⟩
  intro θ ht close
  choose F bounds using fun i => okT i θ ht (close.trans (allT i))
  exact ⟨F,bounds⟩

end Waterdrop.Lens.BottomTrace
