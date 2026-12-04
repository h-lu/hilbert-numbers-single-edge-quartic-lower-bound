module

public import Waterdrop.Lens.SpeedBarrier
public import Waterdrop.Algebra.ShortArcJets
public import Waterdrop.Analysis.BarrierDomination

/-! Sparse rational interpolants in the physical plane. Their graph errors
have certified vanishing orders, spatial degrees and whole-axis bounds. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.SpeedBarrier
open Polynomial Finset ChordExtension BottomTrace
open scoped Polynomial

/-- Polynomial and planar descriptions of the same normalized graph barrier. -/
structure GraphBasis (m r : ℕ) where
  e : Fin (capacity m r+1) → ℕ
  mono : StrictMono e
  last : e (Fin.last (capacity m r))=m*(r-1)
  slots : ∀ i, ∃ a j : ℕ, a+j≤r-1 ∧ e i=a+m*j
  cofactor : ℝ[X]
  factor : SparseBarrier.poly ℝ e=(X-1)^(capacity m r)*cofactor
  positive : ∀ z : ℝ, 0<cofactor.eval z

theorem graphBasis {m r : ℕ} (hm : 2≤m) (ev : Even m) (hr : m≤r) :
    Nonempty (GraphBasis m r) := by
  obtain ⟨e,mono,first,last,parity,slots,_⟩ := exponents hm ev hr
  obtain ⟨R,fac,norm,positive⟩ := SparseBarrier.positive_cofactor e mono.injective
  refine ⟨⟨e,mono,last,fun i => ?_,R,fac,fun z => ?_⟩⟩
  · obtain ⟨a,j,_,cost,eqn⟩ := slots i
    exact ⟨a,j,cost,eqn⟩
  · by_cases pos : 0<z
    · exact positive z pos
    · have h := SparseBarrier.negative_axis mono (order_even ev r) parity first (le_of_not_gt pos)
      rw [fac,eval_mul] at h
      exact pos_of_mul_pos_right h (by simpa using (order_even ev r).pow_nonneg (z-1))

namespace GraphBasis
variable {m r : ℕ}

/-- Rational planar representative in the independent coordinates (z,Y). -/
def powerRep (a j : ℕ) : Plane := MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ j

theorem degree_powerRep (a j : ℕ) : (powerRep a j).totalDegree ≤ a+j := by
  apply (MvPolynomial.totalDegree_mul ..).trans
  have x := MvPolynomial.totalDegree_pow (MvPolynomial.X 0 : Plane) a
  have y := MvPolynomial.totalDegree_pow (MvPolynomial.X 1 : Plane) j
  simp only [MvPolynomial.totalDegree_X, mul_one] at x y
  omega

theorem eval_powerRep (a j : ℕ) (z : ℝ) : point z (z^m) (powerRep a j)=z^(a+m*j) := by
  simp [powerRep,point,pow_add,pow_mul]

theorem planar_barrier (b : GraphBasis m r) :
    ∃ B : Plane, B.totalDegree≤r-1 ∧ ∀ z : ℝ, point z (z^m) B=(SparseBarrier.poly ℝ b.e).eval z := by
  choose a j cost eqn using b.slots
  refine ⟨∑ i, scale (SparseBarrier.weight ℚ b.e i) (powerRep (a i) (j i)),?_,?_⟩
  · exact MvPolynomial.totalDegree_finsetSum_le fun i _ => (degree_scale ..).trans ((degree_powerRep ..).trans (cost i))
  · intro z
    rw [← SparseBarrier.map_real]
    simp only [SparseBarrier.poly,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
      eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,map_sum,point_scale,eval_powerRep,Rat.coe_castHom]
    exact sum_congr rfl fun i _ => by rw [eqn]

theorem last_degree (b : GraphBasis m r) : (SparseBarrier.poly ℝ b.e).natDegree=m*(r-1) := by
  let L := capacity m r
  let j := Fin.last L
  rw [← b.last]
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    exact fun i _ => (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (b.mono.monotone (Fin.le_last i)))
  · apply le_natDegree_of_ne_zero
    have cf : (SparseBarrier.poly ℝ b.e).coeff (b.e j)=SparseBarrier.weight ℝ b.e j := by
      simp only [SparseBarrier.poly,finsetSum_coeff,coeff_C_mul,coeff_X_pow]
      rw [sum_eq_single j]
      · simp
      · intro i _ ne
        simp [b.mono.injective.ne ne.symm]
      · simp
    obtain ⟨w,hw,eqn⟩ := SparseBarrier.signed_weight b.mono j
    rw [cf,eqn]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hw.ne'

/-- Interpolate a unit jet with the first L admissible powers. The
polynomial E records the exact rational error in the unscaled z coordinate. -/
theorem unit_interpolants (b : GraphBasis m r) :
    let L := capacity m r
    ∃ (T : Fin L → Plane) (E : Fin L → ℚ[X]), ∀ k,
      (T k).totalDegree≤r-1 ∧ (X-1)^L ∣ E k ∧ (E k).natDegree < m*(r-1) ∧
      ∀ z : ℝ, point z (z^m) (T k)=(z-1)^(k:ℕ)+((E k).map (Rat.castHom ℝ)).eval z := by
  intro L
  let e := fun i : Fin L => b.e i.castSucc
  obtain ⟨w,R,iden⟩ := ShortArcJets.basis_remainder e (b.mono.injective.comp (Fin.castSucc_injective L))
  choose a j cost eqn using b.slots
  let U := fun k : Fin L => ∑ i : Fin L, C (w k i)*X^(e i)
  let E := fun k : Fin L => U k-(X-1)^(k:ℕ)
  let T := fun k : Fin L => ∑ i : Fin L, scale (w k i) (powerRep (a i.castSucc) (j i.castSucc))
  have index (i : Fin (L+1)) : (i:ℕ)≤b.e i := by
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h := b.mono (Fin.castSucc_lt_succ (i := j))
      change (j:ℕ)≤b.e j.castSucc at ih
      exact Nat.succ_le_of_lt (ih.trans_lt h)
  refine ⟨T,E,?_⟩
  intro k
  refine ⟨MvPolynomial.totalDegree_finsetSum_le (fun i _ =>
    (degree_scale ..).trans ((degree_powerRep ..).trans (cost i.castSucc))),?_,?_,?_⟩
  · have h := congrArg (fun f : ℚ[X] => f.comp (X-1)) (iden k)
    simp only [Polynomial.sum_comp,mul_comp,C_comp,pow_comp,add_comp,one_comp,X_comp,
      show 1+(X-1:ℚ[X])=X by ring] at h
    exact ⟨(R k).comp (X-1),sub_eq_of_eq_add' (by simpa only [U] using h)⟩
  · have ub : (U k).natDegree≤b.e (Fin.last L)-1 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      have hi : e i<b.e (Fin.last L) := b.mono i.castSucc_lt_last
      have h := (natDegree_C_mul_le (w k i) (X^(e i):ℚ[X])).trans (natDegree_X_pow_le _)
      omega
    have kl := k.isLt
    have top := index (Fin.last L)
    change L≤b.e (Fin.last L) at top
    have powD : ((X-1:ℚ[X])^(k:ℕ)).natDegree=k := by simp [show (X-1:ℚ[X])=X-C 1 by simp]
    have h := natDegree_sub_le (U k) ((X-1)^(k:ℕ))
    rw [powD] at h
    change (U k-(X-1)^(k:ℕ)).natDegree<_
    rw [← b.last]
    change _ < b.e (Fin.last L)
    omega
  · intro z
    have rep : point z (z^m) (T k)=((U k).map (Rat.castHom ℝ)).eval z := by
      simp only [T,map_sum,point_scale,eval_powerRep,U,Polynomial.map_sum,
        Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Rat.coe_castHom]
      exact sum_congr rfl fun i _ => by dsimp [e]; rw [eqn]
    rw [rep]
    simp [E]

end GraphBasis
end Waterdrop.Lens.SpeedBarrier
