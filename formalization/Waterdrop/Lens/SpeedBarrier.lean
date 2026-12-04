module

public import Waterdrop.Allocation.SpeedPowers
public import Waterdrop.Algebra.SparseBarrier
public import Waterdrop.Lens.TraceForms

/-! The three spatial speed capacities and the two diagonal barriers in
the degree tests (5.3). The graph Y=z^m is used on the whole real line. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.SpeedBarrier
open ChordExtension BottomTrace SpeedPowers Finset Polynomial
open scoped Polynomial

def capacity (m r : ℕ) := m*r-m^2/2

theorem order_even {m : ℕ} (ev : Even m) (r : ℕ) : Even (capacity m r) := by
  have evenProd := ev.mul_right r
  obtain ⟨h,eqn⟩ := ev
  have mEq : m=2*h := by omega
  have div : m^2/2=2*h^2 := by rw [mEq,mul_pow]; omega
  unfold capacity
  rw [div]
  exact evenProd.tsub (even_two_mul _)

/-- The exact list and its indexing used in the barrier sums. -/
theorem exponents {m r : ℕ} (hm : 2≤m) (ev : Even m) (hr : m≤r) :
    ∃ e : Fin (capacity m r+1) → ℕ, StrictMono e ∧ e 0=0 ∧ e (Fin.last (capacity m r))=m*(r-1) ∧
      (∀ i, e i%2=(i:ℕ)%2) ∧ (∀ i, ∃ a j : ℕ, a<m ∧ a+j≤r-1 ∧ e i=a+m*j) ∧
      (∀ k, k ∈ powers m r ↔ ∃ i, e i=k) := by
  let l := powers m r
  have len : l.length=capacity m r+1 := length_powers hm ev hr
  let e := fun i : Fin (capacity m r+1) => l[(i:ℕ)]'(by rw [len]; exact i.isLt)
  have mono : StrictMono e := fun i j h => List.pairwise_iff_getElem.mp (sorted m r) i j (by change _<l.length; rw [len]; exact i.isLt)
    (by change _<l.length; rw [len]; exact j.isLt) h
  have hz : 0 ∈ l := by
    apply List.mem_append.mpr (Or.inl ?_)
    apply prefix_mem.mpr
    refine ⟨0,by omega,0,?_,by simp⟩
    simp only [width,Nat.sub_zero,min_eq_left hr]
    omega
  obtain ⟨j,hj,zero⟩ := List.mem_iff_getElem.mp hz
  have first : e 0=0 := by
    let i : Fin (capacity m r+1) := ⟨j,by rwa [← len]⟩
    have h := mono.monotone (Fin.zero_le i)
    change e 0≤l[j] at h
    exact Nat.eq_zero_of_le_zero (h.trans_eq zero)
  have body : (rowsBefore m r (r-1)).length=capacity m r := by simpa [l,powers] using len
  refine ⟨e,mono,first,?_,fun i => alternating ev r i (by change _<l.length; rw [len]; exact i.isLt),
    fun i => planar_budget (by omega) (by omega) (List.getElem_mem ..),?_⟩
  · simp [e,l,powers,List.getElem_append_right,body]
  · intro k
    constructor
    · intro mem
      obtain ⟨j,hj,eqn⟩ := List.mem_iff_getElem.mp mem
      exact ⟨⟨j,by rwa [← len]⟩,eqn⟩
    · rintro ⟨i,rfl⟩
      exact List.getElem_mem ..

/-- A rational physical polynomial of degree ≤ r−1 realizes the paper's
normalized Lagrange barrier on Y=z^m. Its cofactor at 1 is one and its
value is strictly positive everywhere else on the real z axis. -/
theorem physical_barrier (p : Parameters) {r : ℕ} (hm : 2≤p.m) (ev : Even p.m) (hr : p.m≤r) :
    let L := capacity p.m r
    ∃ (e : Fin (L+1) → ℕ) (B : Plane) (R : ℚ[X]),
      StrictMono e ∧ e 0=0 ∧ e (Fin.last L)=p.m*(r-1) ∧
      (∀ k, k ∈ powers p.m r ↔ ∃ i, e i=k) ∧ B.totalDegree≤r-1 ∧
      (∀ x y : ℝ, point x y p.Y=(point x y p.z)^p.m →
        point x y B=((SparseBarrier.poly ℚ e).map (Rat.castHom ℝ)).eval (point x y p.z)) ∧
      SparseBarrier.poly ℚ e=(X-1)^L*R ∧ R.eval 1=1 ∧
      (∀ z : ℝ, z≠1 → 0<((SparseBarrier.poly ℚ e).map (Rat.castHom ℝ)).eval z) := by
  intro L
  obtain ⟨e,mono,first,last,parity,slots,allE⟩ := exponents hm ev hr
  choose a j ha costs eqn using slots
  let B : Plane := ∑ i, scale (SparseBarrier.weight ℚ e i) (monom p (a i) (j i))
  obtain ⟨R,factor,norm⟩ := SparseBarrier.factored ℚ e mono.injective
  refine ⟨e,B,R,mono,first,last,allE,?_,?_,factor,norm,?_⟩
  · exact MvPolynomial.totalDegree_finsetSum_le fun i _ => (degree_scale ..).trans ((degree_monom ..).trans (costs i))
  · intro x y curve
    simp only [B,map_sum,point_scale,monom,map_pow,map_mul,curve,SparseBarrier.poly,Polynomial.map_sum,
      Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Rat.coe_castHom]
    exact sum_congr rfl fun i _ => by rw [eqn,pow_add,pow_mul]
  · intro z ne
    rw [SparseBarrier.map_real]
    by_cases pos : 0<z
    · obtain ⟨S,hS,_,sign⟩ := SparseBarrier.positive_cofactor e mono.injective
      rw [hS,eval_mul,eval_pow,eval_sub,eval_X,eval_one]
      exact mul_pos ((order_even ev r).pow_pos (sub_ne_zero.mpr ne)) (sign z pos)
    · exact SparseBarrier.negative_axis mono (order_even ev r) parity first (le_of_not_gt pos)

/-- Every admissible allocation supplies the required two degrees of slack
in all three blocks. The cut-off and scale do not enter the count. -/
theorem admissible_capacities {D m : ℕ} {region : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m region rule=true) (i : Fin 3) :
    let A := Allocation.parameters D m region rule
    let r := A.r+(2-(i:ℤ))*((m:ℤ)+1)
    let J := 2*A.n+(2-(i:ℤ))*A.s
    m≤r.toNat ∧ (powers m r.toNat).length=capacity m r.toNat+1 ∧
      Even (capacity m r.toNat) ∧ J+2≤(capacity m r.toNat:ℤ) := by
  intro A r J
  have raw := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp ok).1)
  have dom := of_decide_eq_true raw.1
  have hm : 2≤m := dom.1
  have ev : Even m := Nat.even_iff.mpr dom.2.1
  have base : region.nu*(m:ℤ)≤A.r := dom.2.2.1
  have ib : (i:ℤ) ∈ ([0,1,2] : List ℤ) := by fin_cases i <;> decide
  have budget := of_decide_eq_true ((List.all_eq_true.mp raw.2) _ ib)
  change J+2≤(m:ℤ)*r-(m:ℤ)^2/2 at budget
  have rlo : (m:ℤ)≤r := by
    have term : 0 ≤ (2-(i:ℤ))*((m:ℤ)+1) := mul_nonneg (by have := i.isLt; omega) (by positivity)
    change _ ≤ A.r+_
    cases region <;> simp only [Region.nu] at base <;> omega
  have hr : m≤r.toNat := by omega
  refine ⟨hr,length_powers hm ev hr,order_even ev r.toNat,?_⟩
  have cast : (r.toNat:ℤ)=r := by omega
  have lc : m^2/2 ≤ m*r.toNat := by
    have mul := Nat.mul_le_mul_left m hr
    rw [← sq] at mul
    omega
  dsimp [capacity]
  push_cast [Nat.cast_sub lc,cast]
  exact budget

end Waterdrop.Lens.SpeedBarrier
