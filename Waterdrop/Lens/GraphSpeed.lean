module

public import Waterdrop.Lens.GraphError

/-! A common rational diagonal correction of all three graph interpolation
errors, uniform down to arbitrarily small rational scales. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.SpeedBarrier
open Polynomial ChordExtension BottomTrace
open scoped Polynomial

def form (a b c u v : ℝ) := a*u^2+b*u*v+c*v^2

theorem mixed_term {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (u v : ℝ) :
    2*(Real.sqrt (a*b)*|u| * |v|)≤a*u^2+b*v^2 := by
  have sq := sq_nonneg (Real.sqrt a*|u| -Real.sqrt b*|v|)
  rw [Real.sqrt_mul ha]
  nlinarith only [sq,show (Real.sqrt a*|u|)^2=a*u^2 by rw [mul_pow,Real.sq_sqrt ha,sq_abs],
    show (Real.sqrt b*|v|)^2=b*v^2 by rw [mul_pow,Real.sq_sqrt hb,sq_abs]]

/-- A single coefficient K works on both diagonals and for every direction
of the quadratic form. -/
theorem correct_diagonals {a b e₀ e₁ e₂ K : ℝ} (ha : 0≤a) (hb : 0≤b) (hK : 0≤K)
    (h₀ : |e₀|≤K*a) (h₁ : |e₁|≤K*Real.sqrt (a*b)) (h₂ : |e₂|≤K*b) (u v : ℝ) :
    0≤form (e₀+2*K*a) e₁ (e₂+2*K*b) u v := by
  have low₀ := mul_le_mul_of_nonneg_right (abs_le.mp h₀).1 (sq_nonneg u)
  have low₂ := mul_le_mul_of_nonneg_right (abs_le.mp h₂).1 (sq_nonneg v)
  have cross := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (abs_nonneg u)) (abs_nonneg v))
  rw [← abs_mul,← abs_mul] at cross
  have low₁ := (abs_le.mp cross).1
  have am := mul_le_mul_of_nonneg_left (mixed_term ha hb u v) hK
  dsimp [form]
  nlinarith only [low₀,low₁,low₂,am,mul_nonneg (mul_nonneg hK ha) (sq_nonneg u),
    mul_nonneg (mul_nonneg hK hb) (sq_nonneg v)]

def diagonal {m r : ℕ} (b : GraphBasis m r) (α : ℝ) (J : ℕ) (z : ℝ) :=
  (SparseBarrier.poly ℝ b.e).eval z/α^J

theorem diagonal_nonneg {m r : ℕ} (ev : Even m) (b : GraphBasis m r) {α : ℝ} (ha : 0<α)
    (J : ℕ) (z : ℝ) : 0≤diagonal b α J z := by
  unfold diagonal
  rw [b.factor,eval_mul,eval_pow,eval_sub,eval_X,eval_one]
  exact div_nonneg (mul_nonneg ((order_even ev r).pow_nonneg _) (b.positive z).le) (pow_nonneg ha.le _)

theorem weight_div {m r₀ r₂ i j k : ℕ} (a : GraphBasis m r₀) (b : GraphBasis m r₂)
    {α : ℝ} (ha : 0<α) (mid : i+k=2*j) (z : ℝ) :
    weightAt a b z/α^j = Real.sqrt (diagonal a α i z*diagonal b α k z) := by
  simp only [diagonal,div_mul_div_comm,← pow_add,mid,show α^(2*j)=(α^j)^2 by rw [← pow_mul,Nat.mul_comm]]
  rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq (pow_nonneg ha.le _)]
  rfl

theorem small_weight {m r₀ r₂ L J : ℕ} (a : GraphBasis m r₀) (b : GraphBasis m r₂)
    (mid : capacity m r₀+capacity m r₂=2*L) (slack : J+2≤L) :
    ∃ C > (0:ℝ), ∀ α : ℝ, 0<α → α≤1 → ∀ x : ℝ, |x|≤1 →
      weightAt a b (1+α*x)/α^J ≤ C*α^2 := by
  obtain ⟨C,hC,bnd⟩ := weight_near a b mid
  refine ⟨C,hC,?_⟩
  intro α ha small x hx
  have ax : |α*x|≤α := by rw [abs_mul,abs_of_pos ha]; exact mul_le_of_le_one_right ha.le hx
  have win : 1+α*x∈Set.Icc (0:ℝ) 2 := by obtain ⟨l,h⟩ := abs_le.mp ax; constructor <;> linarith
  have h := bnd _ win
  rw [add_sub_cancel_left] at h
  apply (div_le_iff₀ (pow_pos ha _)).mpr
  rw [mul_assoc,← pow_add]
  exact h.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) ax _).trans
    (pow_le_pow_of_le_one ha.le small (by omega))) hC.le)

def J (n s i : ℕ) := 2*n+(2-i)*s

/-- Common scale and rational planar coefficients for a corrected quadratic
on the reference graph (z,Y)=(1+αx,(1+αx)^m). -/
structure GraphSpeed (m r E : ℕ) (P : Fin 3 → ℚ[X]) (α : ℚ) (C : ℝ) where
  U : Fin 3 → Plane
  cost : ∀ i, (U i).totalDegree≤r+(2-(i:ℕ))*E-1
  majorizes : ∀ x u v : ℝ, let z := 1+(α:ℝ)*x
    form (((P 0).map (Rat.castHom ℝ)).eval x) (((P 1).map (Rat.castHom ℝ)).eval x)
      (((P 2).map (Rat.castHom ℝ)).eval x) u v ≤
    form (point z (z^m) (U 0)) (point z (z^m) (U 1)) (point z (z^m) (U 2)) u v
  close : ∀ x : ℝ, |x|≤1 → ∀ i, let z := 1+(α:ℝ)*x
    |point z (z^m) (U i)-((P i).map (Rat.castHom ℝ)).eval x|≤C*(α:ℝ)^2

/-- Both endpoint bases are fixed before the interpolation scale. Each of
the three blocks uses its own capacity, with the geometric mean in the middle. -/
theorem graph_speed {m r E n s : ℕ} (hm : 2≤m) (even : Even m) (hr : m≤r)
    (P : Fin 3 → ℚ[X]) (deg : ∀ i, (P i).natDegree≤J n s i)
    (room : ∀ i : Fin 3, J n s i+2≤capacity m (r+(2-(i:ℕ))*E)) :
    ∃ C > (0:ℝ), ∀ α : ℚ, 0<α → α≤1 → Nonempty (GraphSpeed m r E P α C) := by
  let d := fun i : Fin 3 => r+(2-(i:ℕ))*E
  let b := fun i : Fin 3 => (graphBasis hm even (by dsimp [d]; omega : m≤d i)).some
  have lo : m^2/2≤m*r := by have h := Nat.mul_le_mul_left m hr; rw [← sq] at h; omega
  have cases3 (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega
  have v₀ : ((0:Fin 3):ℕ)=0 := by decide
  have v₁ : ((1:Fin 3):ℕ)=1 := by decide
  have v₂ : ((2:Fin 3):ℕ)=2 := by decide
  have midL : capacity m (d 0)+capacity m (d 2)=2*capacity m (d 1) := by
    simp only [d,v₀,v₁,v₂,Nat.sub_zero,Nat.sub_self,zero_mul,add_zero,show 2-1=1 by decide,one_mul]
    simp only [capacity,Nat.mul_add, Nat.mul_left_comm m 2 E]
    omega
  have midD : m*(d 0-1)+m*(d 2-1)=2*(m*(d 1-1)) := by
    have h (k : ℕ) : r+k-1=(r-1)+k := by omega
    simp only [d,v₀,v₁,v₂,Nat.sub_zero,Nat.sub_self,zero_mul,add_zero,show 2-1=1 by decide,one_mul]
    rw [h,h,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm m 2 E]
    omega
  have block (i : Fin 3) :
      ∃ K > (0:ℝ), ∃ H > (0:ℝ), ∀ α : ℚ, 0<α → α≤1 →
        ∃ V : Plane, V.totalDegree≤d i-1 ∧ ∀ x : ℝ,
          let z := 1+(α:ℝ)*x
          let D₀ := diagonal (b 0) α (J n s 0) z
          let D₂ := diagonal (b 2) α (J n s 2) z
          let w := (![D₀,Real.sqrt (D₀*D₂),D₂] : Fin 3 → ℝ) i
          |point z (z^m) V-((P i).map (Rat.castHom ℝ)).eval x| ≤ K*w ∧
            (|x|≤1 → w≤H*(α:ℝ)^2) := by
    have step {r₀ r₂ : ℕ} (l : GraphBasis m r₀) (h : GraphBasis m r₂)
        (ml : capacity m r₀+capacity m r₂=2*capacity m (d i))
        (md : m*(r₀-1)+m*(r₂-1)=2*(m*(d i-1))) :
        ∃ K > (0:ℝ), ∃ H > (0:ℝ), ∀ α : ℚ, 0<α → α≤1 →
        ∃ V : Plane, V.totalDegree≤d i-1 ∧ ∀ x : ℝ,
          let z := 1+(α:ℝ)*x
          let w := weightAt l h z/(α:ℝ)^(J n s i)
          |point z (z^m) V-((P i).map (Rat.castHom ℝ)).eval x| ≤ K*w ∧ (|x|≤1 → w≤H*(α:ℝ)^2) := by
        have slack : J n s i+2≤capacity m (d i) := room i
        obtain ⟨K,hK,u⟩ := interpolate_block (b i) l h ml md (P i) (deg i) (by omega)
        obtain ⟨H,hH,near⟩ := small_weight l h ml slack
        refine ⟨K,hK,H,hH,?_⟩
        intro α ha cap
        have ap : 0<(α:ℝ) := by exact_mod_cast ha
        obtain ⟨V,cost,est⟩ := u α ha cap
        refine ⟨V,cost,?_⟩
        intro x z w
        have h := est z
        have xeq : (z-1)/(α:ℝ)=x := by dsimp [z]; field_simp; ring
        rw [xeq,mul_comm] at h
        exact ⟨(le_div_iff₀ (pow_pos ap _)).mpr h |>.trans_eq (mul_div_assoc ..),
          near α ap (by exact_mod_cast cap) x⟩
    have eqDiag {r' : ℕ} (c : GraphBasis m r') (α : ℚ) (j : ℕ) (z : ℝ) :
        weightAt c c z/(α:ℝ)^j=diagonal c α j z := by
      unfold weightAt diagonal
      rw [← sq,Real.sqrt_sq]
      rw [c.factor,eval_mul,eval_pow,eval_sub,eval_X,eval_one]
      exact mul_nonneg ((order_even even r').pow_nonneg _) (c.positive z).le
    rcases cases3 i with rfl|rfl|rfl
    · simpa only [Matrix.cons_val_zero,eqDiag,v₀] using step (b 0) (b 0) (by omega) (by omega)
    · obtain ⟨K,hK,H,hH,f⟩ := step (b 0) (b 2) midL midD
      refine ⟨K,hK,H,hH,?_⟩
      intro α ha cap
      simpa only [Matrix.cons_val_one,Matrix.cons_val_zero,v₁,weight_div (b 0) (b 2)
        (by exact_mod_cast ha : 0<(α:ℝ)) (show J n s 0+J n s 2=2*J n s 1 by simp [J]; omega)] using f α ha cap
    · simpa [v₂,eqDiag] using
        step (b 2) (b 2) (by omega) (by omega)
  choose K hK H hH get using block
  obtain ⟨B₀,c₀,g₀⟩ := (b 0).planar_barrier
  obtain ⟨B₂,c₂,g₂⟩ := (b 2).planar_barrier
  obtain ⟨N,hN⟩ := exists_nat_gt (K 0+K 1+K 2)
  have big (i : Fin 3) : K i≤(N:ℝ) := by rcases cases3 i with rfl|rfl|rfl <;> linarith [hK 0,hK 1,hK 2]
  let C := (3*(N:ℝ)+1)*(H 0+H 1+H 2)
  have Cp : 0<C := mul_pos (by positivity) (by linarith [hH 0,hH 1,hH 2])
  refine ⟨C,Cp,?_⟩
  intro α ha cap
  choose V costs est using fun i => get i α ha cap
  let addB := fun (i : Fin 3) (B : Plane) => scale ((2*(N:ℚ))/α^(J n s i)) B
  let U : Fin 3 → Plane := ![V 0+addB 0 B₀,V 1,V 2+addB 2 B₂]
  have ap : 0<(α:ℝ) := by exact_mod_cast ha
  have evalB {i : Fin 3} {B : Plane} (eqn : ∀ z : ℝ, point z (z^m) B=(SparseBarrier.poly ℝ (b i).e).eval z) (z : ℝ) :
      point z (z^m) (addB i B)=2*N*diagonal (b i) α (J n s i) z := by
    simp [addB,point_scale,eqn,diagonal]; ring
  refine ⟨⟨U,?_,?_,?_⟩⟩
  · intro i
    fin_cases i
    · exact (MvPolynomial.totalDegree_add ..).trans (max_le (costs 0) ((degree_scale ..).trans c₀))
    · exact costs 1
    · exact (MvPolynomial.totalDegree_add ..).trans (max_le (costs 2) ((degree_scale ..).trans c₂))
  · intro x u v z
    let a := diagonal (b 0) α (J n s 0) z
    let d₂ := diagonal (b 2) α (J n s 2) z
    have pa : 0≤a := diagonal_nonneg even _ ap _ _
    have pd : 0≤d₂ := diagonal_nonneg even _ ap _ _
    have e₀ := (est 0 x).1.trans (mul_le_mul_of_nonneg_right (big 0) pa)
    have e₁ := (est 1 x).1.trans (mul_le_mul_of_nonneg_right (big 1) (Real.sqrt_nonneg _))
    have e₂ := (est 2 x).1.trans (mul_le_mul_of_nonneg_right (big 2) pd)
    have h := correct_diagonals pa pd (Nat.cast_nonneg N) e₀ e₁ e₂ u v
    change _ ≤ form (point z (z^m) (V 0+addB 0 B₀)) (point z (z^m) (V 1)) (point z (z^m) (V 2+addB 2 B₂)) u v
    rw [map_add,map_add,evalB g₀,evalB g₂]
    unfold form
    rw [v₀,v₂]
    dsimp only [form] at h
    dsimp only [a,d₂,z] at *
    linarith only [h]
  · intro x hx i z
    let a := diagonal (b 0) α (J n s 0) z
    let d₂ := diagonal (b 2) α (J n s 2) z
    let w := (![a,Real.sqrt (a*d₂),d₂] : Fin 3 → ℝ) i
    have err := (est i x).1
    have near : w≤H i*(α:ℝ)^2 := (est i x).2 hx
    have wpos : 0≤w := by fin_cases i <;> first | exact diagonal_nonneg even _ ap _ _ | exact Real.sqrt_nonneg _
    have extra : |point z (z^m) (U i)-point z (z^m) (V i)|≤2*N*w := by
      rcases cases3 i with rfl|rfl|rfl
      · change |point z (z^m) (V 0+addB 0 B₀)-_|≤_
        rw [map_add,add_sub_cancel_left,evalB g₀,v₀]
        exact le_of_eq (abs_of_nonneg (mul_nonneg (show 0≤2*(N:ℝ) by positivity) wpos))
      · change |point z (z^m) (V 1)-point z (z^m) (V 1)|≤_
        rw [sub_self,abs_zero]
        exact mul_nonneg (by positivity) wpos
      · change |point z (z^m) (V 2+addB 2 B₂)-_|≤_
        rw [map_add,add_sub_cancel_left,evalB g₂,v₂]
        exact le_of_eq (abs_of_nonneg (mul_nonneg (show 0≤2*(N:ℝ) by positivity) wpos))
    have total : |point z (z^m) (U i)-((P i).map (Rat.castHom ℝ)).eval x|≤(2*N+K i)*w := by
      have tri := abs_sub_le (point z (z^m) (U i)) (point z (z^m) (V i)) (((P i).map (Rat.castHom ℝ)).eval x)
      change |point z (z^m) (V i)-_|≤K i*w at err
      linarith only [tri,err,extra]
    have coeff : (2*N+K i)*H i ≤ C := by
      apply mul_le_mul (by linarith [big i]) _ (hH i).le (by positivity)
      rcases cases3 i with rfl|rfl|rfl <;> linarith [hH 0,hH 1,hH 2]
    exact total.trans ((mul_le_mul_of_nonneg_left near (by linarith [hK i,Nat.cast_nonneg (α := ℝ) N])).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right coeff (sq_nonneg _)))

end Waterdrop.Lens.SpeedBarrier
