module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! Uniform first-order error estimates for bounded families. The scale
may vary with any index, so a single constant covers all the indices. -/

@[expose] public noncomputable section
namespace Waterdrop
structure ApproximationScale (ι : Type*) where
  size : ι → ℝ
  one_le : ∀ i, 1≤size i

namespace ApproximationScale
variable {ι : Type*} (s : ApproximationScale ι)

theorem positive (i : ι) : 0<s.size i := zero_lt_one.trans_le (s.one_le i)

def Near (f g : ι→ℝ) : Prop :=
  ∃ C≥0, ∀ i, |f i|≤C ∧ |g i|≤C ∧ |f i-g i|≤C/s.size i

variable {s} {f g h k : ι→ℝ}

theorem of_error {B C : ℝ} (bp : 0≤B) (cp : 0≤C) (bounded : ∀ i, |g i|≤B)
    (error : ∀ i, |f i-g i|≤C/s.size i) : s.Near f g := by
  refine ⟨B+C,add_nonneg bp cp,fun i => ⟨?_,by linarith [bounded i],?_⟩⟩
  · have e := (error i).trans (div_le_self cp (s.one_le i))
    have a := abs_add_le (f i-g i) (g i)
    rw [sub_add_cancel] at a
    linarith only [a,bounded i,e]
  · exact (error i).trans (div_le_div_of_nonneg_right (by linarith) (s.positive i).le)

theorem bounded_refl {B : ℝ} (bp : 0≤B) (bound : ∀ i, |f i|≤B) : s.Near f f :=
  ⟨B,bp,fun i => ⟨bound i,bound i,by simp [div_nonneg bp (s.positive i).le]⟩⟩

theorem constant (s : ApproximationScale ι) (x : ℝ) : s.Near (fun _ => x) (fun _ => x) :=
  bounded_refl (abs_nonneg x) (fun _ => le_rfl)

theorem Near.add (a : s.Near f g) (b : s.Near h k) :
    s.Near (fun i => f i+h i) (fun i => g i+k i) := by
  obtain ⟨A,ap,ea⟩ := a
  obtain ⟨B,bp,eb⟩ := b
  refine ⟨A+B,add_nonneg ap bp,fun i => ⟨(abs_add_le ..).trans (add_le_add (ea i).1 (eb i).1),
    (abs_add_le ..).trans (add_le_add (ea i).2.1 (eb i).2.1),?_⟩⟩
  rw [add_sub_add_comm,add_div]
  exact (abs_add_le ..).trans (add_le_add (ea i).2.2 (eb i).2.2)

theorem Near.neg (a : s.Near f g) : s.Near (fun i => -(f i)) (fun i => -(g i)) := by
  obtain ⟨A,hA,e⟩ := a
  exact ⟨A,hA,fun i => by simpa only [abs_neg,neg_sub_neg,abs_sub_comm (g i) (f i)] using e i⟩

theorem Near.sub (a : s.Near f g) (b : s.Near h k) :
    s.Near (fun i => f i-h i) (fun i => g i-k i) := by simpa [sub_eq_add_neg] using a.add b.neg

theorem Near.mul (a : s.Near f g) (b : s.Near h k) :
    s.Near (fun i => f i*h i) (fun i => g i*k i) := by
  obtain ⟨A,ap,ea⟩ := a
  obtain ⟨B,bp,eb⟩ := b
  apply of_error (B:=A*B) (C:=2*A*B) (by positivity) (by positivity)
  · intro i
    rw [abs_mul]
    exact mul_le_mul (ea i).2.1 (eb i).2.1 (abs_nonneg _) ap
  · intro i
    rw [show f i*h i-g i*k i=(f i-g i)*k i+f i*(h i-k i) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    calc _ ≤ (A/s.size i)*B+A*(B/s.size i) := add_le_add
            (mul_le_mul (ea i).2.2 (eb i).2.1 (abs_nonneg _) (div_nonneg ap (s.positive i).le))
            (mul_le_mul (ea i).1 (eb i).2.2 (abs_nonneg _) ap)
         _ = _ := by ring

theorem Near.max (a : s.Near f g) (b : s.Near h k) :
    s.Near (fun i => max (f i) (h i)) (fun i => max (g i) (k i)) := by
  obtain ⟨A,ap,ea⟩ := a
  obtain ⟨B,bp,eb⟩ := b
  let M := Max.max A B
  refine ⟨M,ap.trans (le_max_left ..),fun i => ⟨?_,?_,?_⟩⟩
  · rcases le_total (f i) (h i) with l|r
    · simpa only [max_eq_right l] using (eb i).1.trans (le_max_right A B)
    · simpa only [max_eq_left r] using (ea i).1.trans (le_max_left A B)
  · rcases le_total (g i) (k i) with l|r
    · simpa only [max_eq_right l] using (eb i).2.1.trans (le_max_right A B)
    · simpa only [max_eq_left r] using (ea i).2.1.trans (le_max_left A B)
  · exact (abs_max_sub_max_le_max ..).trans (max_le
      ((ea i).2.2.trans (div_le_div_of_nonneg_right (le_max_left ..) (s.positive i).le))
      ((eb i).2.2.trans (div_le_div_of_nonneg_right (le_max_right ..) (s.positive i).le)))

theorem Near.min (a : s.Near f g) (b : s.Near h k) :
    s.Near (fun i => min (f i) (h i)) (fun i => min (g i) (k i)) := by
  simpa only [max_neg_neg,neg_neg] using (a.neg.max b.neg).neg

theorem Near.perturb (a : s.Near f g) {C : ℝ} (cp : 0≤C)
    (e : ∀ i, |h i-f i|≤C/s.size i) : s.Near h g := by
  obtain ⟨A,ap,ea⟩ := a
  apply of_error ap (add_nonneg cp ap) (fun i => (ea i).2.1)
  intro i
  have b := (abs_add_le (h i-f i) (f i-g i)).trans (add_le_add (e i) (ea i).2.2)
  simpa only [sub_add_sub_cancel,add_div] using b

theorem Near.congr (a : s.Near f g) {F G : ι→ℝ} (left : ∀ i, f i=F i) (right : ∀ i, g i=G i) :
    s.Near F G := (funext left) ▸ (funext right) ▸ a

end ApproximationScale
end Waterdrop
