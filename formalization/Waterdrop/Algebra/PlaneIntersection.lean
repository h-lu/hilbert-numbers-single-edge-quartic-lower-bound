module

public import Waterdrop.Algebra.FinitePointEvaluation
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Nat.Choose.Cast

/-! Affine plane Bézout inequality for distinct common zeros. In a high
total-degree piece, the relations between two relatively prime
multipliers are exactly the multiples of their elementary relation.
Evaluation onto a finite set of common points then gives the degree product. -/

@[expose] public noncomputable section
namespace Waterdrop.AffineIntersection
open MvPolynomial Function Module Set

variable {k : Type*} [Field k]
private abbrev Poly (k : Type*) [Field k] := MvPolynomial (Fin 2) k
private abbrev Space (k : Type*) [Field k] (n : ℕ) := Piece (Fin 2) k n

private def times (P : Poly k) (s t : ℕ) (bound : P.totalDegree+s≤t) :
    Space k s →ₗ[k] Space k t :=
  (((LinearMap.mulLeft k P).comp (restrictTotalDegree (Fin 2) k s).subtype).codRestrict _ (by
    intro x
    exact (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul P x.val).trans
      ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).1 x.property) _).trans bound))))

private theorem dimension (n : ℕ) : finrank k (Space k n)=(n+2).choose 2 := by
  simpa using TauCeti.finrank_restrictTotalDegree (Fin 2) k n

private theorem triangle_bound {t a b m : ℕ}
    (h : m+(t+b+2).choose 2+(t+a+2).choose 2≤(t+2).choose 2+(t+a+b+2).choose 2) : m≤a*b := by
  have bound : (m:ℚ)+((t+b+2).choose 2:ℚ)+((t+a+2).choose 2:ℚ)≤
      ((t+2).choose 2:ℚ)+((t+a+b+2).choose 2:ℚ) := by exact_mod_cast h
  simp only [Nat.cast_choose_two,Nat.cast_add,Nat.cast_ofNat] at bound
  have prod : (m:ℚ)≤(a:ℚ)*b := by linarith only [bound]
  exact_mod_cast prod

/-- Affine Bézout bound on distinct labeled points over any field. -/
theorem card_common_points {ι : Type*} [Fintype ι] {v : ι→Fin 2→k} (inj : Injective v)
    {P Q : MvPolynomial (Fin 2) k} (rel : IsRelPrime P Q)
    (pzero : ∀ i, eval (v i) P=0) (qzero : ∀ i, eval (v i) Q=0) :
    Fintype.card ι≤P.totalDegree*Q.totalDegree := by
  classical
  by_cases hp : P=0
  · subst P
    have unit := isRelPrime_zero_left.mp rel
    have : IsEmpty ι := ⟨fun i => (unit.map (eval (v i))).ne_zero (qzero i)⟩
    simp
  let a := P.totalDegree
  let b := Q.totalDegree
  obtain ⟨t,onto⟩ := surjective_sample inj
  let N := t+a+b
  let E := sample v N
  let L : Space k (t+b) × Space k (t+a) →ₗ[k] Space k N :=
    (times P (t+b) N (by dsimp [N,a]; omega)).coprod (times Q (t+a) N (by dsimp [N,b]; omega))
  let relation : Space k t →ₗ[k] Space k (t+b) × Space k (t+a) :=
    (-(times Q t (t+b) (by dsimp [b]; omega))).prod (times P t (t+a) (by dsimp [a]; omega))
  have relations : L.ker≤relation.range := by
    intro w hw
    have val := congrArg Subtype.val (show L w=0 from hw)
    change P*(w.1 : Poly k)+Q*(w.2 : Poly k)=0 at val
    have div : P∣Q*(w.2 : Poly k) := ⟨-(w.1 : Poly k),by linear_combination val⟩
    obtain ⟨u,y⟩ := rel.dvd_of_dvd_mul_left div
    have small : u.totalDegree≤t := by
      by_cases hu : u=0
      · simp [hu]
      · have le := (mem_restrictTotalDegree _ _ _).1 w.2.property
        rw [y,totalDegree_mul_of_isDomain hp hu] at le
        change P.totalDegree+u.totalDegree≤t+P.totalDegree at le
        omega
    have x : (w.1 : Poly k)= -(Q*u) := by
      apply mul_left_cancel₀ hp
      rw [y] at val
      linear_combination val
    refine ⟨⟨u,(mem_restrictTotalDegree _ _ _).2 small⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · exact x.symm
    · exact y.symm
  have vanish : L.range≤E.ker := by
    rintro _ ⟨w,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext i
    change eval (v i) (P*(w.1 : Poly k)+Q*(w.2 : Poly k))=0
    simp [pzero,qzero]
  have boundKer := (Submodule.finrank_mono relations).trans relation.finrank_range_le
  have boundRange := Submodule.finrank_mono vanish
  have rk := L.finrank_range_add_finrank_ker
  have ev := E.finrank_range_add_finrank_ker
  have full : E.range=⊤ := LinearMap.range_eq_top.mpr (onto N (by dsimp [N]; omega))
  rw [full,finrank_top,Module.finrank_pi] at ev
  rw [Module.finrank_prod] at rk
  change Fintype.card ι+finrank k E.ker=finrank k (Space k N) at ev
  have sumRank : finrank k L.range+finrank k L.ker≤finrank k E.ker+finrank k (Space k t) :=
    Nat.add_le_add boundRange boundKer
  rw [rk] at sumRank
  have dims : Fintype.card ι+finrank k (Space k (t+b))+finrank k (Space k (t+a))≤
      finrank k (Space k t)+finrank k (Space k N) := by
    rw [Nat.add_assoc]
    calc
      _ ≤ Fintype.card ι + (finrank k E.ker+finrank k (Space k t)) := Nat.add_le_add_left sumRank _
      _ = _ := by rw [← Nat.add_assoc,ev,Nat.add_comm]
  simp only [dimension,N] at dims
  exact triangle_bound dims

/-- Any set admitting an injection into the common zero locus is finite
with the same bound. In particular this applies to real points mapped
into a complex affine plane. -/
theorem finite_ncard_common_points {X : Type*} {S : Set X} {v : X→Fin 2→k}
    (inj : Injective v) {P Q : MvPolynomial (Fin 2) k} (rel : IsRelPrime P Q)
    (pzero : ∀ x∈S, eval (v x) P=0) (qzero : ∀ x∈S, eval (v x) Q=0) :
    S.Finite ∧ S.ncard≤P.totalDegree*Q.totalDegree := by
  classical
  have bound (s : Finset X) (hs : ↑s⊆S) : s.card≤P.totalDegree*Q.totalDegree := by
    have count := card_common_points (v:=fun x : s => v x.1) (inj.comp Subtype.val_injective) rel
      (fun x => pzero _ (hs x.2)) (fun x => qzero _ (hs x.2))
    simpa using count
  have finite : S.Finite := by
    by_contra inf
    obtain ⟨s,sub,size⟩ := Set.Infinite.exists_subset_card_eq inf (P.totalDegree*Q.totalDegree+1)
    have := bound s sub
    omega
  refine ⟨finite,?_⟩
  rw [Set.ncard_eq_toFinset_card _ finite]
  exact bound finite.toFinset (by simp)

end Waterdrop.AffineIntersection
