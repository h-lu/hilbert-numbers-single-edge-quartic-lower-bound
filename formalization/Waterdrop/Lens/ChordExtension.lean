module

public import Waterdrop.Lens.Polynomial
public import Waterdrop.Analysis.RationalChord
public import Waterdrop.Analysis.RationalEdgeBlend

/-! The single rational polynomial extension (D.4), with its two restrictions
and one integer weight on a compact union of input intervals. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.ChordExtension
open Polynomial Set Filter RealAxis ChordKernel
open scoped Polynomial Topology
abbrev Plane := Parameters.Poly
abbrev Family := Plane[X]

/-- Include the spatial variable of an edge in the physical plane. -/
def includeSpace : ℚ[X] →+* Plane := eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

/-- Restrict a spatial coefficient of the field to the chord y=0. -/
def onChord : Plane →+* ℚ[X] := MvPolynomial.eval₂Hom C ![X,0]

def point (x y : ℝ) : Plane →+* ℝ := MvPolynomial.eval₂Hom (Rat.castHom ℝ) ![x,y]

def atInput (x y t : ℝ) : Family →+* ℝ := eval₂RingHom (point x y) t

theorem onChord_includeSpace : onChord.comp includeSpace = RingHom.id _ := by
  ext <;> simp [onChord,includeSpace]

theorem point_includeSpace (p : ℚ[X]) (x y : ℝ) : point x y (includeSpace p) = spatialValue p x := by
  have hom : (point x y).comp includeSpace = eval₂RingHom (Rat.castHom ℝ) x := by
    ext <;> simp [point,includeSpace]
  exact (DFunLike.congr_fun hom p).trans (Polynomial.eval_map ..).symm

theorem spatialValue_onChord (p : Plane) (x : ℝ) : spatialValue (onChord p) x = point x 0 p := by
  have hom : (eval₂RingHom (Rat.castHom ℝ) x).comp onChord = point x 0 := by
    ext i
    · simp [onChord,point]
    · fin_cases i <;> simp [onChord,point]
  exact (Polynomial.eval_map ..).trans (DFunLike.congr_fun hom p)

theorem eval_included (p : ℚ[X][X]) (x y t : ℝ) :
    atInput x y t (p.map includeSpace) = evalRat p x t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [evalRat,Polynomial.map_add,map_add] using congrArg₂ (·+·) hp hq
  | monomial i a => simp [atInput,evalRat,readPoint,point_includeSpace,spatialValue]

theorem eval_onChord (p : Family) (x t : ℝ) :
    evalRat (p.map onChord) x t = atInput x 0 t p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [evalRat,Polynomial.map_add,map_add] using congrArg₂ (·+·) hp hq
  | monomial i a =>
    simpa [evalRat,readPoint,atInput,spatialValue] using congrArg (· * t^i) (spatialValue_onChord a x)

/-- The same spatial multiplier is used for the target numerator and speed.
The second form component is the original b throughout. -/
def extend (n ν : ℕ) (Δ : Plane) (base : Family) (target : ℚ[X][X]) : Family :=
  base + C (MvPolynomial.C (n:ℚ)*Δ^ν)*target.map includeSpace

theorem eval_extend (n ν : ℕ) (Δ : Plane) (base : Family) (target : ℚ[X][X]) (x y t : ℝ) :
    atInput x y t (extend n ν Δ base target) =
      atInput x y t base + n*(point x y Δ)^ν*evalRat target x t := by
  have readC (v : Plane) : atInput x y t (C v) = point x y v := by simp [atInput]
  rw [extend,map_add,map_mul,eval_included,readC,map_mul,map_pow]
  simp [point]

theorem restrict_extend (n ν : ℕ) (Δ : Plane) (base : Family) (target : ℚ[X][X]) :
    (extend n ν Δ base target).map onChord =
      weightedSum n ((onChord Δ)^ν) (base.map onChord) target := by
  rw [extend,Polynomial.map_add,Polynomial.map_mul,map_C,Polynomial.map_map,onChord_includeSpace]
  simp [weightedSum,onChord]

/-- Exact bottom trace at every point of Δ=0, for every tangent slope. -/
theorem bottom_trace (n ν : ℕ) (hν : 0 < ν) (Δ : Plane) (a b S : Family)
    (ξ ℓ : ℚ) (P : ℚ[X]) (x y t slope : ℝ) (onBottom : point x y Δ = 0) :
    (atInput x y t (extend n ν Δ a (C P)) + atInput x y t b*slope) /
      atInput x y t (extend n ν Δ S (chordSpeed ξ ℓ)) =
      (atInput x y t a + atInput x y t b*slope)/atInput x y t S := by
  simp only [eval_extend,onBottom,zero_pow hν.ne',mul_zero,zero_mul,add_zero]

/-- Positivity is preserved on the plane for an even gap power and everywhere
the gap is nonnegative for an arbitrary power. -/
theorem speed_positive (n ν : ℕ) (Δ : Plane) (S : Family) (ξ ℓ : ℚ) (x y t : ℝ)
    (base : 0 < atInput x y t S) (gap : Even ν ∨ 0 ≤ point x y Δ) :
    0 < atInput x y t (extend n ν Δ S (chordSpeed ξ ℓ)) := by
  have power : 0 ≤ (point x y Δ)^ν := gap.elim (fun h => h.pow_nonneg _) (fun h => pow_nonneg h _)
  rw [eval_extend]
  exact add_pos_of_pos_of_nonneg base (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) power)
    (zero_le_one.trans (chordSpeed_lower ..)))

/-- Given the positive base speed and the physical chord gap, all sufficiently
large integer weights read the prescribed chord on the whole compact set in
value and ordinary first derivative. The endpoints may have zero gap. -/
theorem chord_transfer (p : Parameters) (ν : ℕ) (a S : Family) (ξ ℓ : ℚ) (P : ℚ[X])
    {T : Set ℝ} (hT : IsCompact T)
    (base : ∀ x ∈ Icc (-1:ℝ) 1, ∀ t ∈ T, 0 < atInput x 0 t S)
    (nonneg : ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ point x 0 p.Δ)
    (positive : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < point x 0 p.Δ) {ε : ℝ} (tol : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      let A := extend n ν p.Δ a (C P)
      let speed := extend n ν p.Δ S (chordSpeed ξ ℓ)
      let E := fun t => edgeIntegral (A.map onChord) (speed.map onChord) t -
        edgeIntegral (C P) (chordSpeed ξ ℓ) t
      ∃ d < ε, ∀ t ∈ T, DifferentiableAt ℝ E t ∧ max |E t| |deriv E t| ≤ d := by
  have weight (x : ℝ) : spatialValue ((onChord p.Δ)^ν) x = (point x 0 p.Δ)^ν := by
    simp only [spatialValue,Polynomial.map_pow,eval_pow]
    rw [← spatialValue_onChord]
    rfl
  obtain ⟨e,lim,H⟩ := weighted_edge_C1 hT (a.map onChord) (S.map onChord) (C P) (chordSpeed ξ ℓ)
    (fun x hx t ht => eval_onChord S x t ▸ base x hx t ht)
    (fun x t => zero_lt_one.trans_le (chordSpeed_lower ξ ℓ x t)) ((onChord p.Δ)^ν)
    (fun x hx => weight x ▸ pow_nonneg (nonneg x hx) ν)
    (fun x hx => weight x ▸ pow_pos (positive x hx) ν)
  filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds tol)] with n hn en
  exact ⟨hn,e n,en,by simpa only [restrict_extend] using H n⟩

end Waterdrop.Lens.ChordExtension
