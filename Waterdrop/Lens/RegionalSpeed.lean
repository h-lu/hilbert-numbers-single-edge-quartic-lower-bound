module

public import Waterdrop.Lens.GraphSpeed
public import Waterdrop.Lens.PlaneBounds

/-! Strict positivity of the radial and gap extension in Appendix D.3.
All coefficients are shared by all real inputs and directions. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.SpeedBarrier
open ChordExtension BottomTrace PlaneBounds

def boxSize (x y : ℝ) := max 1 (max |x| |y|)
def radial (x y : ℝ) := 1+x^2+y^2

theorem box_radial (x y : ℝ) {d : ℕ} (even : Even d) :
    (boxSize x y)^d≤(radial x y)^(d/2) := by
  have b : (boxSize x y)^2≤radial x y := by
    dsimp [boxSize,radial]; simp only [max_def]; split_ifs <;> nlinarith [sq_abs x,sq_abs y,sq_nonneg x,sq_nonneg y]
  obtain ⟨k,eqn⟩ := even
  have h : d=2*k := by omega
  rw [h,show 2*k/2=k by omega,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) b k

/-- Quantitative domination outside one box, uniform over homogeneous
directions. The spatial degrees are one below the radial block budgets. -/
theorem exterior_positive (U : Fin 3 → Plane) (d : Fin 3 → ℕ)
    (cost : ∀ i, (U i).totalDegree≤d i-1) (degreePos : ∀ i, 0<d i)
    (mid : d 0+d 2=2*d 1) (even₀ : Even (d 0)) (even₂ : Even (d 2))
    {α ρ : ℝ} (ha : 0<α) (cap : α≤1) (hp : 0<ρ) :
    ∃ B > (0:ℝ), ∀ x y : ℝ, B≤boxSize x y → ∀ u v : ℝ, u^2+v^2>0 →
      let z := 1+α*x
      let R := radial x y
      0<form (point z y (U 0)+ρ*R^(d 0/2)) (point z y (U 1)) (point z y (U 2)+ρ*R^(d 2/2)) u v := by
  choose K hK grow using fun i => growth (U i)
  let k := fun i : Fin 3 => K i*2^(U i).totalDegree
  have kp (i : Fin 3) : 0<k i := mul_pos (hK i) (by positivity)
  let C := k 0+k 1+k 2
  have allK (i : Fin 3) : k i≤C := by
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl|rfl|rfl <;> dsimp only [C] <;> linarith [kp 0,kp 1,kp 2]
  have Cp := (kp 0).trans_le (allK 0)
  refine ⟨4*C/ρ+1,by positivity,?_⟩
  intro x y far u v uv z R
  let w := boxSize x y
  have one : 1≤w := le_max_left ..
  have wp : 0<w := zero_lt_one.trans_le one
  have xw : |x|≤w := (le_max_left ..).trans (le_max_right ..)
  have yw : |y|≤w := (le_max_right ..).trans (le_max_right ..)
  have zw : |z|≤2*w := by
    change |1+α*x|≤_
    have h := abs_add_le (1:ℝ) (α*x)
    rw [abs_one,abs_mul,abs_of_pos ha] at h
    linarith [mul_le_of_le_one_left (abs_nonneg x) cap]
  have large : C≤(ρ/4)*w := by
    change 4*C/ρ+1≤w at far
    have h := (div_le_iff₀ hp).mp (by linarith : 4*C/ρ≤w)
    linarith
  have bounds (i : Fin 3) : |point z y (U i)|≤(ρ/4)*w^(d i) := by
    have h := grow i z y (2*w) (by linarith) zw (by linarith)
    rw [mul_pow,← mul_assoc] at h
    have h' : |point z y (U i)| ≤ C*w^(d i-1) := h.trans (mul_le_mul (allK i)
      (pow_le_pow_right₀ one (cost i)) (pow_nonneg wp.le _) ((kp i).le.trans (allK i)))
    apply h'.trans
    have step := mul_le_mul_of_nonneg_right large (pow_nonneg wp.le (d i-1))
    have e : d i-1+1=d i := by have := degreePos i; omega
    calc _ ≤ (ρ/4*w)*w^(d i-1) := step
         _ = (ρ/4)*(w^(d i-1)*w) := by ring
         _ = _ := by rw [← pow_succ,e]
  have midval : Real.sqrt (w^(d 0)*w^(d 2))=w^(d 1) := by
    rw [← pow_add,mid,Nat.mul_comm 2,pow_mul,Real.sqrt_sq (pow_nonneg wp.le _)]
  have basic := correct_diagonals (pow_nonneg wp.le (d 0)) (pow_nonneg wp.le (d 2)) (by positivity : 0≤ρ/4)
    (bounds 0) (midval ▸ bounds 1) (bounds 2) u v
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (box_radial x y even₀) hp.le) (sq_nonneg u)
  have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (box_radial x y even₂) hp.le) (sq_nonneg v)
  have a₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_le_pow₀ one (n := d 0)) hp.le) (sq_nonneg u)
  have b₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_le_pow₀ one (n := d 2)) hp.le) (sq_nonneg v)
  dsimp only [form] at basic ⊢
  dsimp only [w,R] at *
  nlinarith only [basic,a,b,a₁,b₁,mul_pos hp uv]

/-- Rational gap constant for both positivity classes. In the closed-lens
case the conclusion holds on the entire epigraph. -/
theorem regional_positive (region : Region) {m : ℕ} (U : Fin 3 → Plane) (d : Fin 3 → ℕ)
    (cost : ∀ i, (U i).totalDegree≤d i-1) (degreePos : ∀ i, 0<d i)
    (mid : d 0+d 2=2*d 1) (even₀ : Even (d 0)) (even₂ : Even (d 2))
    {α ρ : ℝ} (ha : 0<α) (cap : α≤1) (hp : 0<ρ)
    (graph : ∀ x u v : ℝ, let z := 1+α*x
      0≤form (point z (z^m) (U 0)) (point z (z^m) (U 1)) (point z (z^m) (U 2)) u v) :
    ∃ C₁ : ℕ, 0<C₁ ∧ ∀ x y u v : ℝ, u^2+v^2>0 →
      (region=.closedLens → (1+α*x)^m≤y) →
      let z := 1+α*x
      let R := radial x y
      let gap := (C₁:ℝ)*(y-z^m)^region.nu.toNat
      0<form (point z y (U 0)+ρ*R^(d 0/2)+gap) (point z y (U 1))
        (point z y (U 2)+ρ*R^(d 2/2)+gap) u v := by
  obtain ⟨B,hB,ext⟩ := exterior_positive U d cost degreePos mid even₀ even₂ ha cap hp
  choose c hc lips using fun i => vertical (U i) (fun z => z^m) (continuous_id.pow _) (1+B)
  let K := c 0+c 1+c 2
  have kp : 0<K := add_pos (add_pos (hc 0) (hc 1)) (hc 2)
  have allK (i : Fin 3) : c i≤K := by
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl|rfl|rfl <;> dsimp only [K] <;> linarith [hc 0,hc 1,hc 2]
  obtain ⟨N,big⟩ := exists_nat_gt (2*K+(2*K)^2/ρ)
  have N₁ : 2*K<(N:ℝ) := by linarith [div_nonneg (sq_nonneg (2*K)) hp.le]
  have N₂ : (2*K)^2<(N:ℝ)*ρ := (div_lt_iff₀ hp).mp (by linarith)
  have Np : 0<(N:ℝ) := by linarith
  refine ⟨N,by exact_mod_cast Np,?_⟩
  intro x y u v uv allowed z R gap
  have gapPos : 0≤gap := by
    cases region with
    | plane => exact mul_nonneg Np.le (sq_nonneg _)
    | closedLens =>
      have g := allowed rfl
      change 0≤(N:ℝ)*(y-z^m)^1
      rw [pow_one]; exact mul_nonneg Np.le (sub_nonneg.mpr g)
  by_cases far : B≤boxSize x y
  · have h := ext x y far u v uv
    change 0<form (point z y (U 0)+ρ*R^_) _ (point z y (U 2)+ρ*R^_) u v at h
    dsimp only [form] at h ⊢
    linarith only [h,mul_nonneg gapPos (sq_nonneg u),mul_nonneg gapPos (sq_nonneg v)]
  have xb : |x|≤B := ((le_max_left ..).trans (le_max_right ..) : |x|≤boxSize x y).trans (le_of_not_ge far)
  have yb : |y|≤B := ((le_max_right ..).trans (le_max_right ..) : |y|≤boxSize x y).trans (le_of_not_ge far)
  have zb : |z|≤1+B := by
    have h := abs_add_le (1:ℝ) (α*x)
    rw [abs_one,abs_mul,abs_of_pos ha] at h
    linarith [mul_le_of_le_one_left (abs_nonneg x) cap]
  let t := |y-z^m|
  have lk (i : Fin 3) : |point z y (U i)-point z (z^m) (U i)|≤K*t :=
    (lips i z y zb (by linarith)).trans (mul_le_mul_of_nonneg_right (allK i) (abs_nonneg _))
  have basic := correct_diagonals (a := (1:ℝ)) (b := (1:ℝ)) zero_le_one zero_le_one
    (mul_nonneg kp.le (abs_nonneg _)) (by simpa using lk 0) (by simpa using lk 1) (by simpa using lk 2) u v
  have g := graph x u v
  have strict : 0<ρ+gap-2*K*t := by
    cases region with
    | closedLens =>
      have nonneg : 0≤y-z^m := sub_nonneg.mpr (allowed rfl)
      change 0<ρ+N*(y-z^m)^1-2*K*|y-z^m|
      rw [abs_of_nonneg nonneg,pow_one]
      linarith only [hp,mul_le_mul_of_nonneg_right N₁.le nonneg]
    | plane =>
      change 0<ρ+N*(y-z^m)^2-2*K*|y-z^m|
      apply pos_of_mul_pos_left (b := ρ) _ hp.le
      have h := mul_le_mul_of_nonneg_right N₂.le (sq_nonneg (y-z^m))
      rw [← sq_abs (y-z^m)] at h ⊢
      nlinarith only [h,sq_nonneg (ρ-2*(2*K)*|y-z^m|),sq_pos_of_pos hp]
  have Rp : 1≤R := by dsimp [R,radial]; nlinarith [sq_nonneg x,sq_nonneg y]
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_le_pow₀ Rp (n := d 0/2)) hp.le) (sq_nonneg u)
  have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_le_pow₀ Rp (n := d 2/2)) hp.le) (sq_nonneg v)
  dsimp only [form] at basic g ⊢
  dsimp only [z] at *
  nlinarith only [basic,g,a,b,mul_pos strict uv]

end Waterdrop.Lens.SpeedBarrier
