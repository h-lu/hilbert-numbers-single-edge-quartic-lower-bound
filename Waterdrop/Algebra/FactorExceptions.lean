module

public import Mathlib

/-! Finite coefficient exceptions for relatively prime pairs in a unique
factorization domain. The parameter field may be smaller than the
coefficient field of the polynomials. -/

@[expose] public noncomputable section
namespace Waterdrop.FactorExceptions
open Set UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [UniqueFactorizationMonoid R]

/-- All common divisors divide one fixed nonzero element. If each
irreducible can occur at only one parameter, the exceptional set is finite. -/
theorem finite_common {ι : Type*} {F G : ι→R} {Q : R} (nz : Q≠0)
    (common : ∀ t d, d∣F t → d∣G t → d∣Q)
    (unique : ∀ d, Irreducible d → ∀ s t, d∣F s → d∣G s → d∣F t → d∣G t → s=t) :
    {t | ¬IsRelPrime (F t) (G t)}.Finite := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let factors := (normalizedFactors Q).toFinset
  let bad := fun d : R => {t | d∣F t ∧ d∣G t}
  have each (d : R) (hd : d∈factors) : (bad d).Subsingleton := by
    have irr := irreducible_of_normalized_factor d (Multiset.mem_toFinset.mp hd)
    exact fun _ hs _ ht => unique d irr _ _ hs.1 hs.2 ht.1 ht.2
  apply (factors.finite_toSet.biUnion (fun d hd => (each d hd).finite)).subset
  intro t ht
  by_contra outside
  apply ht
  intro d df dg
  by_contra nonunit
  have dq := common t d df dg
  have dn : d≠0 := fun eq => nz (zero_dvd_iff.mp (eq ▸ dq))
  obtain ⟨p,irr,pd⟩ := WfDvdMonoid.exists_irreducible_factor nonunit dn
  obtain ⟨q,mem,assoc⟩ := exists_mem_normalizedFactors_of_dvd nz irr (pd.trans dq)
  exact outside (mem_iUnion₂.mpr ⟨q,Multiset.mem_toFinset.mpr mem,
    assoc.dvd_iff_dvd_left.mp (pd.trans df),assoc.dvd_iff_dvd_left.mp (pd.trans dg)⟩)

variable {K : Type*} [Field K] (i : K →+* R)

omit [UniqueFactorizationMonoid R] in
/-- The difference of two readings isolates the slope up to a unit. -/
theorem dvd_slope {d A P : R} {s t : K} (ne : s≠t)
    (ds : d∣A+i s*P) (dt : d∣A+i t*P) : d∣P := by
  have diff := dvd_sub ds dt
  have eq : A+i s*P-(A+i t*P)=i (s-t)*P := by rw [map_sub]; ring
  exact (((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map i).dvd_mul_left).mp (eq ▸ diff)

/-- Translating the second member of a polynomial pair avoids all common
irreducible factors outside a finite set of scalars. -/
theorem bad_translations {A : R} (nz : A≠0) (B : R) :
    {t : K | ¬IsRelPrime A (B+i t)}.Finite := by
  apply finite_common (Q := A) nz (fun _ _ df _ => df)
  intro d irr s t _ ds _ dt
  by_contra ne
  exact irr.not_dvd_one (dvd_slope i ne (P := 1) (by simpa using ds) (by simpa using dt))

/-- Both rational translations can be chosen strictly positive below
any prescribed real cap, with the first component nonzero. -/
theorem small_rational_shifts [Nontrivial R] (i : ℚ →+* R) (A B : R) {δ : ℝ} (pos : 0<δ) :
    ∃ s t : ℚ, 0<(s:ℝ) ∧ (s:ℝ)<δ ∧ 0<(t:ℝ) ∧ (t:ℝ)<δ ∧
      A+i s≠0 ∧ IsRelPrime (A+i s) (B+i t) := by
  obtain ⟨m,mp,md⟩ := exists_rat_btwn pos
  have many := Set.Ioo_infinite (show (0:ℚ) < m by exact_mod_cast mp)
  have one : {s : ℚ | A+i s=0}.Subsingleton := fun x hx y hy =>
    i.injective (add_left_cancel (hx.trans hy.symm))
  obtain ⟨s,hs,good⟩ := many.exists_notMem_finite one.finite
  obtain ⟨t,ht,rel⟩ := many.exists_notMem_finite (bad_translations i good B)
  exact ⟨s,t,by exact_mod_cast hs.1,(show (s:ℝ) < m by exact_mod_cast hs.2).trans md,
    by exact_mod_cast ht.1,(show (t:ℝ) < m by exact_mod_cast ht.2).trans md,good,not_not.mp rel⟩

/-- The common factors of two affine equations are exceptional at only
finitely many parameters if the slopes are relatively prime and the
fixed determinant is nonzero. -/
theorem affine_exceptions (F G P Q : R) (rel : IsRelPrime P Q) (nz : F*Q-G*P≠0) :
    {t : K | ¬IsRelPrime (F+i t*P) (G+i t*Q)}.Finite := by
  apply finite_common nz
  · intro t d df dg
    have id : F*Q-G*P=(F+i t*P)*Q-(G+i t*Q)*P := by ring
    rw [id]
    exact dvd_sub (dvd_mul_of_dvd_left df _) (dvd_mul_of_dvd_left dg _)
  · intro d irr s t fs gs ft gt
    by_contra ne
    exact irr.not_isUnit (rel (dvd_slope i ne fs ft) (dvd_slope i ne gs gt))

/-- A finite set of real exceptions leaves an entire punctured positive
interval. The origin itself can be exceptional. -/
theorem positive_gap {E : Set ℝ} (finite : E.Finite) :
    ∃ d>0, ∀ t∈Ioo 0 d, t∉E := by
  have away : (E \ {0}).Finite := finite.sdiff
  obtain ⟨d,dp,ball⟩ := Metric.mem_nhds_iff.mp (away.isClosed.isOpen_compl.mem_nhds (x := 0) (by simp))
  refine ⟨d,dp,?_⟩
  intro t ht bad
  have hb : t∈Metric.ball 0 d := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1] using ht.2
  exact ball hb ⟨bad,by simpa only [mem_singleton_iff] using ht.1.ne'⟩

end Waterdrop.FactorExceptions
