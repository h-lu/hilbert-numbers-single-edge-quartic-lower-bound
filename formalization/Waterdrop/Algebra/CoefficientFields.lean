module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic

/-! Complex numbers with both coordinates in a real subfield, and descent
of nodal polynomials and modular inverses over a coefficient field. -/

@[expose] public noncomputable section
namespace Waterdrop.CoefficientFields
open Polynomial Lagrange Finset Complex
open scoped Polynomial

def complexify (S : Subfield ℝ) : Subfield ℂ where
  carrier := {z | z.re ∈ S ∧ z.im ∈ S}
  zero_mem' := ⟨S.zero_mem,S.zero_mem⟩
  one_mem' := ⟨S.one_mem,S.zero_mem⟩
  add_mem' := fun ha hb => ⟨S.add_mem ha.1 hb.1,S.add_mem ha.2 hb.2⟩
  neg_mem' := fun ha => ⟨S.neg_mem ha.1,S.neg_mem ha.2⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨by rw [mul_re]; exact S.sub_mem (S.mul_mem ha.1 hb.1) (S.mul_mem ha.2 hb.2),
      by rw [mul_im]; exact S.add_mem (S.mul_mem ha.1 hb.2) (S.mul_mem ha.2 hb.1)⟩
  inv_mem' := by
    intro z hz
    have norm : normSq z ∈ S := S.add_mem (S.mul_mem hz.1 hz.1) (S.mul_mem hz.2 hz.2)
    exact ⟨by rw [inv_re]; exact S.div_mem hz.1 norm,
      by rw [inv_im]; exact S.div_mem (S.neg_mem hz.2) norm⟩

abbrev rationalReals : Subfield ℝ := (Rat.castHom ℝ).fieldRange
abbrev gaussianRationals : Subfield ℂ := complexify rationalReals

theorem ofReal_mem {S : Subfield ℝ} {x : ℝ} (h : x ∈ S) : (x:ℂ) ∈ complexify S :=
  ⟨h,S.zero_mem⟩

theorem subring_coeff_iff {R : Type*} [CommRing R] (T : Subring R) (p : R[X]) :
    p ∈ liftsRing T.subtype ↔ ∀ i, p.coeff i ∈ T := by
  rw [← lifts_iff_liftsRing,lifts_iff_coeff_lifts]
  exact forall_congr' fun i => ⟨fun ⟨x,hx⟩ => hx ▸ x.property,
    fun h => ⟨⟨p.coeff i,h⟩,rfl⟩⟩

section Polynomial
variable {K : Type*} [Field K] (S : Subfield K)

/-- Polynomial expressions that have representatives over S. -/
abbrev polynomials := liftsRing S.subtype

theorem coeff_iff (p : K[X]) : p ∈ polynomials S ↔ ∀ i, p.coeff i ∈ S :=
  subring_coeff_iff S.toSubring p

theorem C_mem {x : K} (hx : x ∈ S) : C x ∈ polynomials S :=
  (lifts_iff_liftsRing _ _).mp (C_mem_lifts S.subtype ⟨x,hx⟩)

theorem X_mem : X ∈ polynomials S := (lifts_iff_liftsRing _ _).mp (X_mem_lifts S.subtype)

theorem nodal_mem {ι : Type*} (J : Finset ι) {a : ι → K} (ha : ∀ i ∈ J, a i ∈ S) :
    nodal J a ∈ polynomials S :=
  (polynomials S).prod_mem (fun i hi => (polynomials S).sub_mem (X_mem S) (C_mem S (ha i hi)))

theorem eval_mem {p : K[X]} (hp : p ∈ polynomials S) {x : K} (hx : x ∈ S) : p.eval x ∈ S := by
  obtain ⟨p,rfl⟩ := (mem_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hp)
  let y : S := ⟨x,hx⟩
  change (p.map S.subtype).eval (S.subtype y) ∈ S
  rw [eval_map_apply]
  exact (p.eval y).property

theorem derivative_mem {p : K[X]} (hp : p ∈ polynomials S) : p.derivative ∈ polynomials S := by
  obtain ⟨p,rfl⟩ := (mem_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hp)
  rw [derivative_map]
  exact (lifts_iff_liftsRing _ _).mp ((mem_lifts _).mpr ⟨_,rfl⟩)

theorem division_mem {p b : K[X]} (hp : p ∈ polynomials S) (hb : b ∈ polynomials S)
    (monic : b.Monic) : p %ₘ b ∈ polynomials S ∧ p /ₘ b ∈ polynomials S := by
  obtain ⟨p,rfl⟩ := (mem_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hp)
  obtain ⟨b,rfl⟩ := (mem_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hb)
  have hm := monic_map_iff.mp monic
  constructor <;> apply (lifts_iff_liftsRing _ _).mp <;> apply (mem_lifts _).mpr
  · exact ⟨p %ₘ b,map_modByMonic S.subtype hm⟩
  · exact ⟨p /ₘ b,map_divByMonic S.subtype hm⟩

/-- A Bézout inverse over an extension descends to the coefficient field. -/
theorem inverse_over_subfield {F B : K[X]} (hF : F ∈ polynomials S) (hB : B ∈ polynomials S)
    (hc : IsCoprime F B) : ∃ g : S[X], B ∣ F*g.map S.subtype-1 := by
  obtain ⟨f,rfl⟩ := (mem_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hF)
  obtain ⟨b,rfl⟩ := (mem_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hB)
  obtain ⟨g,k,bez⟩ := (Polynomial.isCoprime_map S.subtype).mp hc
  have div : b ∣ f*g-1 := ⟨-k,by linear_combination bez⟩
  exact ⟨g,by simpa using Polynomial.map_dvd S.subtype div⟩

end Polynomial
end Waterdrop.CoefficientFields
