module

public import Waterdrop.Allocation.Integer

/-! Uniform feasibility at every degree, including both parities at the
lower endpoint. -/

@[expose] public section
namespace Waterdrop.Allocation

private theorem trace_two (g : Region) (p : ℤ) (hp : 1 ≤ p) :
    traceBudget 2 g p = 2*p+4-g.nu := by
  cases g <;> simp [traceBudget,Region.nu] <;>
    rw [max_eq_right (by omega)] <;> omega

private theorem ceiling_bounds (u b : ℤ) (hu : 19 ≤ u ∧ u ≤ 24) (hb : 8 ≤ b) :
    let s := (u+2+(b+2)-1)/(b+2)
    1 ≤ s ∧ s ≤ 3 ∧ u+2 ≤ (b+2)*s := by
  dsimp only
  let x := u+2+(b+2)-1
  have hd : 0 < b+2 := by omega
  have h₁ := Int.ediv_mul_add_emod x (b+2)
  have h₂ := Int.emod_lt_of_pos x hd
  have h₃ := Int.emod_nonneg x hd.ne'
  change 1 ≤ x/(b+2) ∧ x/(b+2) ≤ 3 ∧ u+2 ≤ (b+2)*(x/(b+2))
  refine ⟨(Int.le_ediv_iff_mul_le hd).2 (by dsimp [x]; omega),?_,?_⟩
  · have : x/(b+2) < 4 := (Int.ediv_lt_iff_lt_mul hd).2 (by dsimp [x]; omega)
    omega
  · rw [mul_comm (b+2)]
    dsimp [x] at *
    omega

theorem uniform_two_admissible (D : ℕ) (hD : 12 ≤ D) (g : Region) :
    admissible D 2 g .uniformTwo = true := by
  let d := evenDegree D
  let p := numeratorBudget D g
  let n := d-10
  let W := 2*p+4-g.nu
  let b := p+1-g.nu*2
  let u := W-1-2*n
  let s := (u+2+(b+2)-1)/(b+2)
  let q := u-s+n
  let gain := if s%2=1 ∧ q-n+3 ≤ (b+1)*s then (1:ℤ) else 0
  have facts : 12 ≤ d ∧ 11 ≤ p ∧ 2 ≤ n ∧ 1 ≤ g.nu ∧ g.nu ≤ 2 ∧
      2*g.nu ≤ d-8 ∧ 19 ≤ u ∧ u ≤ 24 ∧ 8 ≤ b ∧ 2*n ≤ 2*(p-9)+4-g.nu := by
    dsimp [d,p,n,b,u,W]
    cases g <;> simp [Region.nu,evenDegree,numeratorBudget] <;> (try split_ifs) <;> omega
  obtain ⟨hd,hp,hn,hν,hν',hr,hu,hu',hb,hlast⟩ := facts
  obtain ⟨hs,hs',htail⟩ := ceiling_bounds u b ⟨hu,hu'⟩ hb
  change 1 ≤ s at hs
  change s ≤ 3 at hs'
  change u+2 ≤ (b+2)*s at htail
  have htail' : q+gain-n+2 ≤ (b+1)*s := by
    dsimp only [gain]
    split_ifs with h
    · omega
    · dsimp only [q]
      linarith
  have base : (2*(d-3*2-2)-2^2/2-2)/2 = n := by dsimp [n]; omega
  have row : parameters D 2 g .uniformTwo =
      ⟨d-8,p,W,2*(p-9)+4-g.nu,n,0,0,b,s,q,q+gain⟩ := by
    dsimp only [parameters,Rule.order,Rule.usesMoments,Bool.false_and,ite_false]
    norm_num only [Nat.cast_ofNat, Bool.false_eq_true, ite_false]
    have W' := trace_two g p (by omega)
    have last' := trace_two g (p-9) (by omega)
    have n' : min ((2*(d-3*2-2)-2^2/2-2)/2) ((2*(p-9)+4-g.nu)/2) = n := by
      rw [base, min_eq_left (by omega)]
    dsimp [s,u,W,q,b,n,gain,p,d] at *
    simp [W', last', n']
    omega
  unfold admissible
  rw [row]
  norm_num [Rule.order,List.range_succ,trace_two g (p-3) (by omega),
    trace_two g (p-6) (by omega)]
  dsimp only [q,u,W,n,b] at *
  omega

theorem admissibleCounts_nonempty (D : ℕ) (hD : 12 ≤ D) (g : Region) :
    ∃ c, c ∈ admissibleCounts D g := by
  exact ⟨_,mem_admissibleCounts_iff.mpr ⟨2,.uniformTwo,uniform_two_admissible D hD g,rfl⟩⟩

theorem two_le_count {D m : ℕ} {g : Region} {rule : Rule}
    (ok : admissible D m g rule = true) : 2 ≤ rowCount (parameters D m g rule) rule := by
  let R := parameters D m g rule
  have tests := of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  obtain ⟨_,_,_,_,hn,hk,hq,_,_,_,_⟩ := tests
  change 2 ≤ R.n at hn
  change R.k ≤ R.n-2 at hk
  change R.k ≤ R.q-R.n at hq
  have hk₀ : 0 ≤ R.k := by
    dsimp [R,parameters]
    split <;> omega
  have hstar : R.q ≤ R.qStar := by
    dsimp [R,parameters]
    split <;> omega
  have hL : (1:ℤ) ≤ rule.order := by cases rule <;> decide
  have hbase : R.n*(R.n-1) ≤ 2*(R.n*R.qStar) := by
    nlinarith [mul_nonneg (by omega : 0 ≤ R.n) (by omega : 0 ≤ R.qStar-R.n),
      sq_nonneg R.n]
  have hpenalty : R.k*(2*R.n-R.k+1) ≤ (rule.order:ℤ)*R.n*(R.n+1) := by
    have h := mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ R.n*(R.n+1) by
      apply mul_nonneg <;> omega)
    nlinarith [sq_nonneg (R.n-R.k)]
  have hsum : (0:ℤ) ≤ (((marked R.n.toNat).map (·+2)).sum : ℕ) := by positivity
  change 2 ≤ R.n*R.qStar - R.n*(R.n-1)/2 + R.qStar-R.n+2 +
    (((marked R.n.toNat).map (·+2)).sum : ℕ) +
    (rule.order:ℤ)*R.n*(R.n+1)/2-R.k*(2*R.n-R.k+1)/2
  omega

theorem count_nonnegative {D m : ℕ} {g : Region} {rule : Rule}
    (ok : admissible D m g rule = true) : 0 ≤ rowCount (parameters D m g rule) rule :=
  (by decide : (0:ℤ) ≤ 2).trans (two_le_count ok)

private theorem max_is_entry {xs : List ℕ} (h : ∃ c, c ∈ xs) : xs.foldr max 0 ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases xs with _|⟨y,ys⟩
    · simp
    · have hy := ih ⟨y,by simp⟩
      simp only [List.foldr_cons, List.mem_cons] at *
      rcases le_total ((y::ys).foldr max 0) x with hle|hle
      · exact Or.inl (max_eq_left hle)
      · change x ≤ max y (ys.foldr max 0) at hle
        rw [max_eq_right hle]
        exact Or.inr hy

/-- The maximum (5.4) is attained and is an upper bound on the signed
formula (4.3) of every admissible row, at every degree in Theorem 1.1. -/
theorem guarantee_isGreatest (D : ℕ) (hD : 12 ≤ D) (g : Region) :
    IsGreatest {x : ℤ | ∃ m rule, admissible D m g rule = true ∧
      rowCount (parameters D m g rule) rule = x} (guarantee D g : ℤ) := by
  obtain ⟨m,rule,hr,he⟩ := mem_admissibleCounts_iff.mp
    (max_is_entry (admissibleCounts_nonempty D hD g))
  refine ⟨⟨m,rule,hr,?_⟩,?_⟩
  · unfold guarantee
    rw [← he,Int.toNat_of_nonneg (count_nonnegative hr)]
  · rintro x ⟨k,rule',hr',rfl⟩
    have h := (guarantee_le_iff D g _).1 le_rfl k rule' hr'
    omega

/-- In particular the selected list contains a signed bracket at every
degree and in either region. -/
theorem two_le_guarantee (D : ℕ) (hD : 12≤D) (g : Region) : 2≤guarantee D g := by
  obtain ⟨_,_,ok,eq⟩ := (guarantee_isGreatest D hD g).1
  have := two_le_count ok
  omega

end Waterdrop.Allocation
