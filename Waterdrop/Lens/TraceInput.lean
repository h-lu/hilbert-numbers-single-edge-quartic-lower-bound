module

public import Waterdrop.Lens.TraceApproximation

/-! Assembly of the physical numerator on the moving bottom. The same
two rational polynomials control the value and the ordinary input derivative
on the whole unit input interval. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.BottomTrace
open ChordExtension Set Polynomial
open scoped Polynomial

def series {n : ℕ} (v : Fin n → ℝ) (t : ℝ) := ∑ i, v i*t^(i:ℕ)
def assemble {n : ℕ} (A : Fin n → Plane) : Family := ∑ i : Fin n, monomial (i:ℕ) (A i)

def readFamily (p : Parameters) (A B : Family) (x t : ℝ) :=
  let g := bottomGraph p.m p.d p.α p.θ
  atInput x (g x) t A+atInput x (g x) t B*deriv g x

theorem assemble_coeff {n : ℕ} (A : Fin n → Plane) (i : Fin n) : (assemble A).coeff i=A i := by
  simp [assemble,coeff_monomial,Finsupp.single_apply,← Fin.ext_iff]

theorem assemble_outside {n : ℕ} (A : Fin n → Plane) {k : ℕ} (hk : n≤k) : (assemble A).coeff k=0 := by
  simp [assemble,coeff_monomial,show ∀ i : Fin n, (i:ℕ)≠k from fun i => by omega]

theorem read_assemble {n : ℕ} (p : Parameters) (F : Fin n → Plane × Plane) (x t : ℝ) :
    readFamily p (assemble (fun i => (F i).1)) (assemble (fun i => (F i).2)) x t =
      series (fun i => read p (F i) x) t := by
  simp only [assemble,readFamily,map_sum,Finset.sum_mul,← Finset.sum_add_distrib,series]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [atInput,read]
  ring

theorem eval_target {n : ℕ} (V : ℚ[X][X]) (hn : V.natDegree<n) (x t : ℝ) :
    RealAxis.evalRat V x t = series (fun i : Fin n => ((V.coeff i).map (Rat.castHom ℝ)).eval x) t := by
  let h := (evalRingHom x).comp (mapRingHom (Rat.castHom ℝ))
  have same : RealAxis.evalRat V x t=(V.map h).eval t := by simp [RealAxis.evalRat,RealAxis.readPoint,h,map_map]
  rw [same,(V.map h).eval_eq_sum_range' ((natDegree_map_le ..).trans_lt hn),series,
    Fin.sum_univ_eq_sum_range (fun i => ((V.coeff i).map (Rat.castHom ℝ)).eval x*t^i)]
  simp [coeff_map,h]

private theorem series_bound {n : ℕ} (v : Fin n → ℝ) {δ t : ℝ} (ht : |t| ≤ 1) (h : ∀ i, |v i| ≤ δ) :
    |series v t| ≤ n*δ ∧ |deriv (series v) t| ≤ n^2*δ := by
  have ds : HasDerivAt (series v) (∑ i, v i*((i:ℝ)*t^((i:ℕ)-1))) t :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow (i:ℕ) t).const_mul (v i)
  constructor
  · apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i : Fin n, δ := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,abs_pow]
        exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)).trans (h i)
      _ = _ := by simp
  · rw [ds.deriv]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i : Fin n, δ*n := by
        apply Finset.sum_le_sum
        intro i _
        simp only [abs_mul,abs_pow,Nat.abs_cast]
        have hi : ((i:ℕ):ℝ) ≤ n := by exact_mod_cast i.isLt.le
        exact mul_le_mul (h i) ((mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)).trans hi)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg _) _)) ((abs_nonneg _).trans (h i))
      _ = _ := by simp; ring

/-- Finite-block form of D.2 for the rational bottom numerator. The degree
tests refer directly to its coefficients and the signed allocation capacities.
All field coefficients, both parameters and every block budget occur together. -/
theorem approximate_numerator {m n : ℕ} (hm : 2≤m) (r : Region) (P : Fin n → ℕ)
    (hp : ∀ i, m≤P i+1) (V : ℚ[X][X]) (hn : V.natDegree<n)
    (degree : ∀ i : Fin n, ((V.coeff i).natDegree:ℤ) < Allocation.traceBudget m r (P i))
    {ε : ℝ} (hε : 0<ε) :
    ∃ α₀ > (0:ℝ), ∀ α : ℚ, 0<α → (α:ℝ)<α₀ → ∃ θ₀ > (0:ℝ), ∀ θ : ℚ, 0<θ → (θ:ℝ)<θ₀ →
      let p := Parameters.mk m ((m:ℤ)+1-r.nu).toNat α θ
      ∃ A B : Family, (∀ i : Fin n, (A.coeff i).totalDegree ≤ P i ∧ (B.coeff i).totalDegree ≤ P i) ∧
        (∀ k ≥ n, A.coeff k=0 ∧ B.coeff k=0) ∧ ∀ x ∈ Icc (-1:ℝ) 1, ∀ t : ℝ, |t|≤1 →
          let E := fun u => readFamily p A B x u-RealAxis.evalRat V x u
          DifferentiableAt ℝ E t ∧ max |E t| |deriv E t| < ε := by
  let δ := ε/((n:ℝ)+1)^2
  have dp : 0<δ := div_pos hε (by positivity)
  obtain ⟨A₀,hA₀,forA⟩ := approximate_blocks hm r P hp (fun i => V.coeff i) degree dp
  refine ⟨A₀,hA₀,?_⟩
  intro α ha small
  obtain ⟨T,hT,forT⟩ := forA α ha small
  refine ⟨T,hT,?_⟩
  intro θ ht close p
  obtain ⟨F,bounds⟩ := forT θ ht close
  refine ⟨assemble (fun i => (F i).1),assemble (fun i => (F i).2),fun i => by
    simpa only [assemble_coeff] using And.intro (bounds i).1 (bounds i).2.1,
    fun k hk => ⟨assemble_outside _ hk,assemble_outside _ hk⟩,?_⟩
  intro x hx t near E
  let v := fun i : Fin n => read p (F i) x-((V.coeff i).map (Rat.castHom ℝ)).eval x
  have iden : E=series v := by
    funext u
    dsimp only [E]
    rw [read_assemble,eval_target V hn]
    simp [series,v,sub_mul,Finset.sum_sub_distrib]
  have smooth : DifferentiableAt ℝ (series v) t := by unfold series; fun_prop
  have h := series_bound v near fun i => ((bounds i).2.2 x hx).le
  rw [iden]
  refine ⟨smooth,max_lt_iff.mpr ⟨h.1.trans_lt ?_,h.2.trans_lt ?_⟩⟩ <;>
    rw [show ε=((n:ℝ)+1)^2*δ from by dsimp [δ]; field_simp] <;>
    apply mul_lt_mul_of_pos_right _ dp <;> nlinarith [sq_nonneg (n:ℝ)]

end Waterdrop.Lens.BottomTrace
