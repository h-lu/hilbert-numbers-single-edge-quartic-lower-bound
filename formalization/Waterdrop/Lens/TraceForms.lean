module

public import Waterdrop.Lens.BottomTangent
public import Waterdrop.Allocation.TracePowers
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Rational representatives of individual trace powers on the physical
arc. The degree bound applies after the affine transformation of both
components. The shifted representative uses the exact (D.2) congruence. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.BottomTrace
open ChordExtension MvPolynomial Set Filter
open scoped Topology

inductive Slot where
  | plain (a j : ℕ)
  | tangent (j : ℕ)
  | shifted (a k : ℕ)
  deriving DecidableEq

def Slot.cost : Slot → ℕ
  | .plain a j => a+j
  | .tangent j => j
  | .shifted a k => a+k+1

def Slot.power (m d : ℕ) : Slot → ℕ
  | .plain a j => a+m*j
  | .tangent j => m-1+m*j
  | .shifted a k => a+m*(k+d)

def Slot.valid (d : ℕ) : Slot → Prop
  | .shifted .. => 1<d
  | _ => True

theorem exists_slot {m d P : ℕ} (hm : 2≤m) (hp : m≤P+1) (hd : 0<d) (i : TracePowers.indices m d P) :
    ∃ s : Slot, s.cost≤P ∧ s.valid d ∧ s.power m d = TracePowers.exponent m i := by
  obtain ⟨⟨a,j⟩,mem⟩ := i
  obtain ⟨ha,hj⟩ := TracePowers.mem_indices.mp mem
  rcases TracePowers.mem_levels.mp hj with ⟨last,lo⟩|⟨other,lo|⟨low,hi⟩⟩
  · exact ⟨.tangent j,lo,trivial,by dsimp [Slot.power,TracePowers.exponent]; congr 1; omega⟩
  · exact ⟨.plain a j,by dsimp [Slot.cost]; omega,trivial,rfl⟩
  · by_cases h : j≤P-a
    · exact ⟨.plain a j,by dsimp [Slot.cost]; omega,trivial,rfl⟩
    · exact ⟨.shifted a (j-d),by dsimp [Slot.cost]; omega,by dsimp [Slot.valid]; omega,
        by simp [Slot.power,TracePowers.exponent,Nat.sub_add_cancel low]⟩

def scale (c : ℚ) (F : Plane) := C c * F
def monom (p : Parameters) (a j : ℕ) := p.z^a*p.Y^j
def intercept (p : Parameters) := (1-p.α)^(p.m*p.d)-slope p.α (p.m*p.d)*(1-p.α)
def divisor (p : Parameters) : ℚ := p.m*(1-(p.d:ℚ))
def lower (p : Parameters) := scale ((1-(p.m:ℚ))*slope p.α (p.m*p.d)) p.z-C ((p.m:ℚ)*intercept p)

/-- Coefficients for dx and dY/α, expressed in the physical coordinates. -/
def components (p : Parameters) : Slot → Plane × Plane
  | .plain a j => (monom p a j,0)
  | .tangent j => (0,scale (p.m:ℚ)⁻¹ (p.Y^j))
  | .shifted a k =>
    let V := monom p a k
    (scale (divisor p)⁻¹ (scale (-(p.m:ℚ)/p.θ) (p.Y*V)-lower p*V),
      scale (p.θ*divisor p)⁻¹ (p.z*V))

/-- Coefficients for dx and dy in the rational physical plane. -/
def pull (p : Parameters) (F : Plane × Plane) : Plane × Plane :=
  (F.1+scale (slope p.α p.m) F.2,scale (p.β/p.α) F.2)

theorem degree_scale (q : ℚ) (f : Plane) : (scale q f).totalDegree ≤ f.totalDegree :=
  (totalDegree_mul ..).trans (by simp)

theorem degree_coordinates (p : Parameters) : p.z.totalDegree ≤ 1 ∧ p.Y.totalDegree ≤ 1 ∧ (lower p).totalDegree ≤ 1 := by
  have z : p.z.totalDegree ≤ 1 := (totalDegree_add ..).trans (max_le (by simp)
    ((degree_scale ..).trans (by simp)))
  have L : (p.line p.m).totalDegree ≤ 1 := (totalDegree_add ..).trans (max_le (by rw [totalDegree_C]; decide)
    ((degree_scale ..).trans ((totalDegree_sub_C_le ..).trans z)))
  exact ⟨z,(totalDegree_add ..).trans (max_le L ((degree_scale ..).trans (by simp))),
    (totalDegree_sub_C_le ..).trans ((degree_scale ..).trans z)⟩

theorem degree_monom (p : Parameters) (a j : ℕ) : (monom p a j).totalDegree ≤ a+j := by
  obtain ⟨hz,hY,_⟩ := degree_coordinates p
  exact (totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left a hz))
    ((totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left j hY)))

theorem degree_pull (p : Parameters) {F : Plane × Plane} {P : ℕ}
    (ha : F.1.totalDegree ≤ P) (hb : F.2.totalDegree ≤ P) :
    (pull p F).1.totalDegree ≤ P ∧ (pull p F).2.totalDegree ≤ P :=
  ⟨(totalDegree_add ..).trans (max_le ha ((degree_scale ..).trans hb)),(degree_scale ..).trans hb⟩

theorem degree_components (p : Parameters) (s : Slot) :
    (components p s).1.totalDegree ≤ s.cost ∧ (components p s).2.totalDegree ≤ s.cost := by
  obtain ⟨hz,hY,hl⟩ := degree_coordinates p
  cases s with
  | plain a j => exact ⟨degree_monom ..,by simp [components]⟩
  | tangent j => exact ⟨by simp [components],(degree_scale ..).trans ((totalDegree_pow ..).trans
      (by simpa [Slot.cost] using Nat.mul_le_mul_left j hY))⟩
  | shifted a k =>
    have mulV (F : Plane) (b : F.totalDegree ≤ 1) : (F*monom p a k).totalDegree ≤ a+k+1 :=
      (totalDegree_mul ..).trans ((Nat.add_le_add b (degree_monom ..)).trans (by omega))
    exact ⟨(degree_scale ..).trans ((totalDegree_sub ..).trans (max_le
      ((degree_scale ..).trans (mulV _ hY)) (mulV _ hl))),(degree_scale ..).trans (mulV _ hz)⟩

def read (p : Parameters) (F : Plane × Plane) (x : ℝ) : ℝ :=
  let g := bottomGraph p.m p.d p.α p.θ
  point x (g x) F.1+point x (g x) F.2*deriv g x

theorem point_scale (q : ℚ) (x y : ℝ) (f : Plane) :
    point x y (scale q f) = (q:ℝ)*point x y f := by simp [point,scale]

theorem point_z (p : Parameters) (x y : ℝ) : point x y p.z = (coordZ p.α).eval x := by
  simp [point,Parameters.z,coordZ]

theorem point_graph_y {m : ℕ} (hm : 2≤m) (d : ℕ) {α : ℚ} (ha : 0<α) (θ : ℚ) (x : ℝ) :
    let p := Parameters.mk m d α θ
    point x (bottomGraph m d α θ x) p.Y = ordinate m d α θ ((coordZ α).eval x) := by
  dsimp only
  rw [(eval_coordinates ..).1]
  change _ + scaleY m α*((_-_)/scaleY m α) = _
  field_simp [(scaleY_pos hm ha).ne']
  ring

/-- Pointwise exact pullback on the selected physical graph. -/
theorem read_pull (p : Parameters) (F : Plane × Plane) (x : ℝ)
    (tangent : let z := (coordZ p.α).eval x
               let u := ordinate p.m p.d p.α p.θ z
               ordinateSlope p.d p.θ u*((slope p.α p.m:ℝ)+(scaleY p.m p.α/p.α)*deriv (bottomGraph p.m p.d p.α p.θ) x) =
                 spatialSlope p.m p.d p.α p.θ z) :
    let z := (coordZ p.α).eval x
    let u := ordinate p.m p.d p.α p.θ z
    let y := bottomGraph p.m p.d p.α p.θ x
    ordinateSlope p.d p.θ u*read p (pull p F) x =
      ordinateSlope p.d p.θ u*point x y F.1+spatialSlope p.m p.d p.α p.θ z*point x y F.2 := by
  dsimp only at tangent ⊢
  simp only [read,pull,map_add,point_scale,Rat.cast_div]
  rw [show (p.β:ℝ)=scaleY p.m p.α by simp [Parameters.β,scaleY]]
  rw [← tangent]
  ring

end Waterdrop.Lens.BottomTrace
