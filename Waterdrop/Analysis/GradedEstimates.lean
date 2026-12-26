module

public import Waterdrop.Analysis.UniformApproximation

/-! Integer expressions with a uniform leading coefficient after division
by a power of a common scale. Euclidean division and changes of degree
retain an error bounded by one inverse power of the scale. -/

@[expose] public noncomputable section
namespace Waterdrop.ApproximationScale
variable {ι : Type*} {s : ApproximationScale ι}

def Grade (s : ApproximationScale ι) (n : ℕ) (f : ι→ℤ) (u : ι→ℝ) : Prop :=
  s.Near (fun i => (f i:ℝ)/(s.size i)^n) u

variable {m n : ℕ} {f g : ι→ℤ} {u v : ι→ℝ}

theorem Grade.congr (a : s.Grade n f u) {F : ι→ℤ} {U : ι→ℝ}
    (left : ∀ i, f i=F i) (right : ∀ i, u i=U i) : s.Grade n F U :=
  (funext left) ▸ (funext right) ▸ a

theorem Grade.add (a : s.Grade n f u) (b : s.Grade n g v) :
    s.Grade n (fun i => f i+g i) (fun i => u i+v i) := by simpa [Grade,add_div] using Near.add a b

theorem Grade.sub (a : s.Grade n f u) (b : s.Grade n g v) :
    s.Grade n (fun i => f i-g i) (fun i => u i-v i) := by simpa [Grade,sub_div] using Near.sub a b

theorem Grade.mul (a : s.Grade m f u) (b : s.Grade n g v) :
    s.Grade (m+n) (fun i => f i*g i) (fun i => u i*v i) := by
  simpa only [Grade,Int.cast_mul,pow_add,div_mul_div_comm] using Near.mul a b

theorem Grade.max (a : s.Grade n f u) (b : s.Grade n g v) :
    s.Grade n (fun i => max (f i) (g i)) (fun i => max (u i) (v i)) := by
  have e := Near.max a b
  apply e.congr _ (fun _ => rfl)
  intro i
  push_cast
  exact max_div_div_right (pow_nonneg (s.positive i).le n) _ _

theorem Grade.min (a : s.Grade n f u) (b : s.Grade n g v) :
    s.Grade n (fun i => min (f i) (g i)) (fun i => min (u i) (v i)) := by
  have e := Near.min a b
  apply e.congr _ (fun _ => rfl)
  intro i
  push_cast
  exact min_div_div_right (pow_nonneg (s.positive i).le n) _ _

theorem Grade.raise (a : s.Grade n f u) : s.Grade (n+1) f (fun _ => 0) := by
  obtain ⟨A,ap,b⟩ := a
  apply of_error (B:=0) (C:=A) (le_refl _) ap (by simp)
  intro i
  simp only [sub_zero,pow_succ,← div_div,abs_div,abs_of_pos (s.positive i)]
  apply div_le_div_of_nonneg_right _ (s.positive i).le
  simpa only [abs_div] using (b i).1

theorem grade_constant (s : ApproximationScale ι) (x : ℤ) :
    s.Grade 0 (fun _ => x) (fun _ => (x:ℝ)) := by simpa [Grade] using s.constant (x:ℝ)

theorem Grade.half (hn : 1≤n) (a : s.Grade n f u) :
    s.Grade n (fun i => f i/2) (fun i => u i/2) := by
  have h := Near.mul a (s.constant (1/2))
  have e := h.congr (fun i => show (f i:ℝ)/s.size i^n*(1/2)= (f i:ℝ)/2/s.size i^n by ring)
    (fun i => show u i*(1/2)=u i/2 by ring)
  apply e.perturb (C:=1) zero_le_one
  intro i
  have lo : 0≤f i-2*(f i/2) := by omega
  have hi : f i-2*(f i/2)≤1 := by omega
  have lo' : (0:ℝ)≤(f i:ℝ)-2*((f i/2:ℤ):ℝ) := by exact_mod_cast lo
  have hi' : (f i:ℝ)-2*((f i/2:ℤ):ℝ)≤1 := by exact_mod_cast hi
  have err : |((f i/2:ℤ):ℝ)-(f i:ℝ)/2|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have size : s.size i≤s.size i^n := by simpa using pow_le_pow_right₀ (s.one_le i) hn
  rw [← sub_div,abs_div,abs_of_pos (pow_pos (s.positive i) _)]
  exact div_le_div₀ (by norm_num) err (s.positive i) size

theorem Grade.bounded_change (hn : 1≤n) (a : s.Grade n f u) {M : ℝ} (mp : 0≤M)
    (error : ∀ i, |(g i:ℝ)-(f i:ℝ)|≤M) : s.Grade n g u := by
  apply Near.perturb a mp
  intro i
  have size : s.size i≤s.size i^n := by simpa using pow_le_pow_right₀ (s.one_le i) hn
  rw [← sub_div,abs_div,abs_of_pos (pow_pos (s.positive i) _)]
  exact div_le_div₀ mp (error i) (s.positive i) size

/-- A quadratic-size numerator divided by a denominator of at least half
the scale contributes only a first-order error at quadratic scale. -/
theorem Grade.quotient_lower_order (a : s.Grade 2 f u)
    (lower : ∀ i, s.size i≤2*(g i:ℝ)) :
    s.Grade 2 (fun i => f i/g i) (fun _ => 0) := by
  obtain ⟨A,ap,est⟩ := a
  apply of_error (B:=0) (C:=2*A+1) (le_refl _) (by positivity) (by simp)
  intro i
  let d := s.size i
  have dp : 0<d := s.positive i
  have one : 1≤d := s.one_le i
  have low : d≤2*(g i:ℝ) := lower i
  have gp : (0:ℝ)<g i := by linarith
  have gp' : 0<g i := by exact_mod_cast gp
  have eq := Int.ediv_mul_add_emod (f i) (g i)
  have rem := Int.emod_lt_of_pos (f i) gp'
  have nonneg := Int.emod_nonneg (f i) gp'.ne'
  have realEq : ((f i/g i:ℤ):ℝ)*(g i:ℝ)+((f i%g i:ℤ):ℝ)=f i := by exact_mod_cast eq
  have realRem : ((f i%g i:ℤ):ℝ)≤g i := by exact_mod_cast rem.le
  have remPos : 0≤((f i%g i:ℤ):ℝ) := by exact_mod_cast nonneg
  have num : |(f i:ℝ)|≤A*d^2 := by
    have bound := (est i).1
    change |(f i:ℝ)/d^2|≤A at bound
    rwa [abs_div,abs_of_pos (sq_pos_of_pos dp),div_le_iff₀ (sq_pos_of_pos dp)] at bound
  have prod : |((f i/g i:ℤ):ℝ)| * (g i:ℝ)≤A*d^2+(g i:ℝ) := by
    rw [← abs_of_pos gp,← abs_mul,abs_of_pos gp,
      show ((f i/g i:ℤ):ℝ)*(g i:ℝ)=(f i:ℝ)-((f i%g i:ℤ):ℝ) by linarith only [realEq]]
    exact (abs_sub ..).trans (add_le_add num (by rwa [abs_of_nonneg remPos]))
  have lin : |((f i/g i:ℤ):ℝ)|≤2*A*d+1 := by
    apply le_of_mul_le_mul_right (a:=(g i:ℝ)) _ gp
    nlinarith only [prod,mul_le_mul_of_nonneg_left low (mul_nonneg ap dp.le)]
  change |((f i/g i:ℤ):ℝ)/d^2-0|≤(2*A+1)/d
  rw [sub_zero,abs_div,abs_of_pos (sq_pos_of_pos dp),sq,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ dp).mpr (by linarith only [lin,one])) dp.le

end Waterdrop.ApproximationScale
