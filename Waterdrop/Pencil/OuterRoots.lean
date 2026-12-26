module

public import Waterdrop.Pencil.MovingRoots
public import Waterdrop.Pencil.Tail
public import Waterdrop.Analysis.FiniteRootContinuation
public import Waterdrop.Algebra.SimpleRoots

/-! Persistence of all off-scale tail roots of the actual pencil near real
inputs. The multiple cluster at −i is resolved at fixed positive γ before
the scale τ is varied. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Complex Finset Set Filter
open scoped Polynomial Topology

theorem pencil_eval_smooth (n s : ℕ) (Z c : ℕ → ℂ) (γ : ℂ) :
    ContDiff ℂ 1 (fun q : (ℂ × ℂ) × ℂ => (pencilPoly n s Z c γ q.1.1 q.1.2).eval q.2) := by
  simp only [pencilPoly,HermiteJet.cleared,tailPoly,eval_sub,eval_add,eval_C,eval_mul,
    eval_X,eval_finsetSum,eval_nodal,eval_one,eval_pow]
  fun_prop

theorem zero_scale_tail_factor (n s : ℕ) (Z c : ℕ → ℂ) {γ : ℂ} (hg : γ ≠ 0) (t : ℂ) :
    pencilPoly n s Z c γ 0 t = X^n*C γ⁻¹*(tailBase (s-1)-C (γ*(t-Z n))) := by
  rw [pencil_zero_scale]
  apply Polynomial.funext
  intro z
  simp only [tailPoly,eval_mul,eval_pow,eval_add,eval_sub,eval_C,eval_X,eval_one,tailBase_eval]
  field_simp [hg]
  ring

/-- Near a real input t all s outer roots persist simultaneously. Each is
simple, lies below the real axis, and is distinct from every moving pole. -/
theorem outer_roots_germ {n s : ℕ} (hs : 0<s) {η γ : ℝ} (hη : 0<η) (hg : γ ≠ 0) (t : ℝ)
    (below : ∀ z : ℂ, (tailBase (s-1)).eval z = (γ:ℂ)*((t:ℂ)-platform n η n) →
      z.im < 0 ∧ (tailBase (s-1)).derivative.eval z ≠ 0) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0,t), ∃ S : Finset ℂ, S.card = s ∧
      ∀ z ∈ S, (pencilAt n s η γ q.1 q.2).IsRoot z ∧
        (pencilAt n s η γ q.1 q.2).derivative.eval z ≠ 0 ∧ z.im < 0 ∧
        ∀ i<n, z ≠ movingPole n s i η γ q.1 q.2 := by
  classical
  let Z := platform n η
  let c := fun i => (nodeSign n (i+1):ℂ)
  let a := (γ:ℂ)*((t:ℂ)-Z n)
  let p := fun q : ℂ × ℂ => pencilPoly n s Z c γ q.1 q.2
  let base : ℂ × ℂ := (0,t)
  let H := tailBase (s-1)-C a
  let T := H.roots.toFinset
  have deg : H.natDegree = s := by
    have degTail := tailBase_degree (s-1)
    have hlt : (C a).natDegree < (tailBase (s-1)).natDegree := by rw [natDegree_C,degTail]; omega
    change (tailBase (s-1)-C a).natDegree = s
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt,degTail]
    omega
  have hn : H ≠ 0 := fun eq => by rw [eq,natDegree_zero] at deg; omega
  have reg (z : ℂ) (hz : H.IsRoot z) : z.im < 0 ∧ H.derivative.eval z ≠ 0 := by
    have v : (tailBase (s-1)).eval z = a := sub_eq_zero.mp (by simpa [H,IsRoot.def] using hz)
    simpa [H,derivative_sub] using below z v
  have card : T.card = s := (SimpleRoots.card_of_simple H hn (fun z hz => (reg z hz).2)).trans deg
  have rootH (z : ℂ) (hz : z ∈ T) : H.IsRoot z := (mem_roots hn).mp (Multiset.mem_toFinset.mp hz)
  have factor : p base = X^n*C (γ:ℂ)⁻¹*H := zero_scale_tail_factor n s Z c (ofReal_ne_zero.mpr hg) t
  have valid (z : ℂ) (hz : z ∈ T) : (p base).IsRoot z ∧ (p base).derivative.eval z ≠ 0 := by
    have hzero : H.eval z = 0 := rootH z hz
    obtain ⟨lower,simple⟩ := reg z (rootH z hz)
    have nz : z ≠ 0 := fun e => (ne_of_lt lower) (by rw [e]; rfl)
    rw [factor]
    constructor
    · simp [IsRoot.def,hzero]
    · rw [derivative_mul]
      simp only [eval_add,eval_mul,hzero,mul_zero,zero_add,eval_pow,eval_X,eval_C]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ nz) (inv_ne_zero (ofReal_ne_zero.mpr hg))) simple
  let pole := fun (i : ℕ) (q : ℂ × ℂ) => q.1^(n-i)*normalizedBranch n s i Z c γ q
  let P := fun (q : ℂ × ℂ) (z : ℂ) => z.im < 0 ∧ ∀ i<n, z ≠ pole i q
  have near (z : ℂ) (hz : z ∈ T) : ∀ᶠ x : (ℂ × ℂ) × ℂ in 𝓝 (base,z), P x.1 x.2 := by
    have neg := (reg z (rootH z hz)).1
    have avoid (i : ℕ) (hi : i<n) : ∀ᶠ x : (ℂ × ℂ) × ℂ in 𝓝 (base,z), x.2 ≠ pole i x.1 := by
      have sm := (normalizedBranch_germ (s := s) hi Z c γ (t:ℂ)
        (fun j _ => ofReal_ne_zero.mpr (nodeSign_ne n _)) (real_ne_platform hη n i t)
          (real_ne_platform hη n (i+1) t)).2.1
      have ct : ContinuousAt (pole i) base := (continuousAt_fst.pow _).mul sm.continuousAt
      have lim : pole i base = 0 := by simp [pole,base,zero_pow (by omega : n-i≠0)]
      have nz : z ≠ pole i base := fun e => (ne_of_lt neg) (by rw [e,lim]; rfl)
      have lifted : ContinuousAt (pole i ∘ (Prod.fst : (ℂ × ℂ) × ℂ → ℂ × ℂ)) (base,z) :=
        ContinuousAt.comp (x := (base,z)) (f := (Prod.fst : (ℂ × ℂ) × ℂ → ℂ × ℂ)) ct continuousAt_fst
      have diff : ContinuousAt (fun x : (ℂ × ℂ) × ℂ => x.2-pole i x.1) (base,z) :=
        continuousAt_snd.sub lifted
      exact (diff.eventually_ne (sub_ne_zero.mpr nz)).mono fun _ ne => sub_ne_zero.mp ne
    have all := (range n).eventually_all.mpr (fun i hi => avoid i (mem_range.mp hi))
    have sign : ∀ᶠ x : (ℂ × ℂ) × ℂ in 𝓝 (base,z), x.2.im < 0 :=
      (continuous_im.continuousAt.comp (f := Prod.snd) continuousAt_snd).eventually_lt continuousAt_const neg
    filter_upwards [sign,all] with x neg away
    exact ⟨neg,fun i hi => away i (mem_range.mpr hi)⟩
  have persists := FiniteRootContinuation.persist p base T P
    (fun _ _ => (pencil_eval_smooth n s Z c γ).contDiffAt) valid near
  have cast : Continuous (fun q : ℝ × ℝ => ((q.1:ℂ),(q.2:ℂ))) := by fun_prop
  have lim : Tendsto (fun q : ℝ × ℝ => ((q.1:ℂ),(q.2:ℂ))) (𝓝 (0,t)) (𝓝 base) := by
    simpa only [base,ofReal_zero] using (cast.continuousAt (x := (0,t))).tendsto
  filter_upwards [lim.eventually persists] with q hq
  obtain ⟨S,num,good⟩ := hq
  exact ⟨S,num.trans card,good⟩

end Waterdrop.Pencil
