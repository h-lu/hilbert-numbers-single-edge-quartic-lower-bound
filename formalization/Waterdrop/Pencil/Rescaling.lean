module

public import Waterdrop.Pencil.Branches
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Finset Complex
open scoped Polynomial

def tailPoly (s : ℕ) (γ : ℂ) : ℂ[X] := C γ⁻¹*X*(1-C I*X)^(s-1)

def pencilPoly (n s : ℕ) (Z c : ℕ → ℂ) (γ τ t : ℂ) : ℂ[X] :=
  let a := fun i => c i*τ^(n-i)
  HermiteJet.cleared (range n) a (jump Z) (Z 0) (tailPoly s γ) - C t*nodal (range n) a

private theorem scaled_summand {n h i : ℕ} (hh : h < n) (hi : i < n)
    (Z c : ℕ → ℂ) {τ : ℂ} (hτ : τ ≠ 0) (v : ℂ)
    (hw : τ^(n-h)*v ≠ c i*τ^(n-i)) :
    jump Z i*(τ^(n-h)*v)/(τ^(n-h)*v-c i*τ^(n-i)) =
      localTerm Z c h i τ v + (if i<h then jump Z i else 0) +
        (if i=h then jump Z h*v/(v-c h) else 0) := by
  rcases lt_trichotomy i h with hl|rfl|hr
  · have powers : τ^(n-i) = τ^(n-h)*τ^(h-i) := by
      rw [← pow_add]; congr 1; omega
    have den : τ^(n-h)*v-c i*τ^(n-i) = τ^(n-h)*(v-c i*τ^(h-i)) := by rw [powers]; ring
    have hn : v-c i*τ^(h-i) ≠ 0 := by
      intro he
      exact sub_ne_zero.mpr hw (by rw [den,he,mul_zero])
    rw [den, show jump Z i*(τ^(n-h)*v) = τ^(n-h)*(jump Z i*v) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hτ)]
    simp [localTerm, hl, hl.ne]
    field_simp [hn]
    ring
  · have den : τ^(n-i)*v-c i*τ^(n-i) = τ^(n-i)*(v-c i) := by ring
    rw [den, show jump Z i*(τ^(n-i)*v) = τ^(n-i)*(jump Z i*v) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hτ)]
    simp [localTerm]
  · have powers : τ^(n-h) = τ^(n-i)*τ^(i-h) := by
      rw [← pow_add]; congr 1; omega
    have den : τ^(n-h)*v-c i*τ^(n-i) = τ^(n-i)*(τ^(i-h)*v-c i) := by rw [powers]; ring
    rw [den, show jump Z i*(τ^(n-h)*v) = τ^(n-i)*(jump Z i*(τ^(i-h)*v)) by rw [powers]; ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hτ)]
    simp [localTerm,hr,hr.not_gt,hr.ne']

private theorem jump_prefix {n h : ℕ} (hh : h < n) (Z : ℕ → ℂ) :
    (∑ i ∈ range n, if i<h then jump Z i else 0) = Z h - Z 0 := by
  rw [← sum_filter]
  have e : (range n).filter (· < h) = range h := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [e]
  exact sum_range_sub Z h

/-- Before taking zeros, (A.1) is the actual pencil divided by its spatial
scale and the nodal factors away from the selected label. -/
theorem scaled_pencil_factor {n h : ℕ} (s : ℕ) (hh : h < n) (Z c : ℕ → ℂ)
    (γ t v : ℂ) {τ : ℂ} (hτ : τ ≠ 0)
    (hw : ∀ i < n, τ^(n-h)*v ≠ c i*τ^(n-i)) :
    let w := τ^(n-h)*v
    let a := fun i => c i*τ^(n-i)
    (pencilPoly n s Z c γ τ t).eval w =
      τ^(n-h)*(nodal ((range n).erase h) a).eval w * normalized n s h Z c γ τ t v := by
  let w := τ^(n-h)*v
  let a := fun i => c i*τ^(n-i)
  have hnode : v-c h ≠ 0 := by
    intro eq
    apply hw h hh
    rw [sub_eq_zero.mp eq,mul_comm]
  have sums := sum_congr (s₁ := range n) rfl (fun i hi =>
    scaled_summand hh (mem_range.mp hi) Z c hτ v (hw i (mem_range.mp hi)))
  rw [sum_add_distrib,sum_add_distrib,jump_prefix hh] at sums
  simp only [sum_ite_eq',mem_range,hh,ite_true] at sums
  have factor : normalized n s h Z c γ τ t v =
      (v-c h)*(Z 0+tailValue s γ w+(∑ i ∈ range n, jump Z i*w/(w-a i))-t) := by
    change _ = (v-c h)*(Z 0+tailValue s γ (τ^(n-h)*v)+_ - t)
    rw [show (∑ i ∈ range n, jump Z i*w/(w-a i)) = _ from sums]
    unfold normalized jump
    field_simp [hnode]
    ring
  dsimp only
  rw [factor, pencilPoly,eval_sub,eval_mul,eval_C,cleared_at_regular n _ _ (fun i hi => hw i hi)]
  have evalt : (tailPoly s γ).eval w = tailValue s γ w := by simp [tailPoly,tailValue]
  have nod : (nodal (range n) a).eval w =
      (w-a h)*(nodal ((range n).erase h) a).eval w := by
    simp only [eval_nodal]
    exact (mul_prod_erase _ _ (mem_range.mpr hh)).symm
  change (nodal (range n) a).eval w * (Z 0 + (tailPoly s γ).eval w + _) - t*_ = _
  rw [evalt,nod]
  dsimp only [a,w]
  ring

/-- Off the fixed nodes the two equations have exactly the same zeros. -/
theorem normalized_iff_pencil {n h : ℕ} (s : ℕ) (hh : h < n) (Z c : ℕ → ℂ)
    (γ t v : ℂ) {τ : ℂ} (hτ : τ ≠ 0)
    (hw : ∀ i < n, τ^(n-h)*v ≠ c i*τ^(n-i)) :
    normalized n s h Z c γ τ t v = 0 ↔
      (pencilPoly n s Z c γ τ t).IsRoot (τ^(n-h)*v) := by
  change _ ↔ (pencilPoly ..).eval _ = 0
  rw [scaled_pencil_factor s hh Z c γ t v hτ hw]
  have hn := eval_nodal_not_at_node (s := (range n).erase h)
    (fun i hi => hw i (mem_range.mp (mem_erase.mp hi).2))
  simp [pow_ne_zero _ hτ,hn]


open Filter
open scoped Topology ContDiff

/-- Spatial differentiation at a genuine root cancels the scale introduced
by the change of variable. The remaining multiplier is the erased nodal product. -/
theorem scaled_pencil_derivative {n h : ℕ} (s : ℕ) (hh : h<n) (Z c : ℕ → ℂ)
    (γ t v : ℂ) {τ : ℂ} (hτ : τ ≠ 0)
    (away : ∀ i<n, τ^(n-h)*v ≠ c i*τ^(n-i))
    (root : (pencilPoly n s Z c γ τ t).IsRoot (τ^(n-h)*v)) :
    let w := τ^(n-h)*v
    let a := fun i => c i*τ^(n-i)
    (pencilPoly n s Z c γ τ t).derivative.eval w =
      (nodal ((range n).erase h) a).eval w * deriv (normalized n s h Z c γ τ t) v := by
  let e := τ^(n-h)
  let p := pencilPoly n s Z c γ τ t
  let a := fun i => c i*τ^(n-i)
  let N := nodal ((range n).erase h) a
  have he : e ≠ 0 := pow_ne_zero _ hτ
  have hN : N.eval (e*v) ≠ 0 := eval_nodal_not_at_node fun i hi => away i (mem_range.mp (mem_erase.mp hi).2)
  have near : ∀ᶠ z in 𝓝 v, ∀ i ∈ range n, e*z ≠ a i :=
    (eventually_all_finset _).mpr fun i hi =>
      (continuousAt_const.mul continuousAt_id).eventually_ne (away i (mem_range.mp hi))
  have eqn : normalized n s h Z c γ τ t =ᶠ[𝓝 v] fun z => p.eval (e*z)/(e*N.eval (e*z)) := by
    filter_upwards [near] with z hz
    apply (eq_div_iff (mul_ne_zero he (eval_nodal_not_at_node (s := (range n).erase h)
      (fun i hi => hz i (mem_erase.mp hi).2)))).mpr
    exact (mul_comm ..).trans (scaled_pencil_factor s hh Z c γ t z hτ (fun i hi => hz i (mem_range.mpr hi))).symm
  have ed : HasDerivAt (fun z => e*z) e v := by simpa using (hasDerivAt_id' v).const_mul e
  have dp := (p.hasDerivAt (e*v)).comp v ed
  have dn := ((N.hasDerivAt (e*v)).comp v ed).const_mul e
  have hd := ((dp.div dn (mul_ne_zero he hN)).congr_of_eventuallyEq eqn).deriv
  change p.eval (e*v) = 0 at root
  change p.derivative.eval (e*v) = N.eval (e*v) * _
  rw [hd]
  simp only [Function.comp_apply,root,zero_mul,sub_zero]
  field_simp

/-- A continuous normalized value away from zero and its own node stays
off every fixed node after undoing the geometric scale. -/
theorem scaled_avoids_nodes {n h : ℕ} (hh : h < n) {c : ℕ → ℂ} {f : ℂ × ℂ → ℂ} {t : ℂ}
    (hc : ∀ i < n, c i ≠ 0) (continuous : ContinuousAt f (0,t))
    (hzero : f (0,t) ≠ 0) (hcentral : f (0,t) ≠ c h) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (0,t), q.1 ≠ 0 → ∀ i < n, q.1^(n-h)*f q ≠ c i*q.1^(n-i) := by
  have avoids (i : ℕ) (hi : i ∈ range n) :
      ∀ᶠ q : ℂ × ℂ in 𝓝 (0,t), q.1 ≠ 0 → q.1^(n-h)*f q ≠ c i*q.1^(n-i) := by
    rcases lt_trichotomy i h with inner | rfl | outer
    · have hp : h-i ≠ 0 := by omega
      have sep : ∀ᶠ q : ℂ × ℂ in 𝓝 (0,t), f q ≠ c i*q.1^(h-i) :=
        (continuous.sub (continuousAt_const.mul (continuousAt_fst.pow _))).eventually_ne
          (by simpa [zero_pow hp] using hzero) |>.mono (fun _ hne => sub_ne_zero.mp hne)
      filter_upwards [sep] with q hsep hq
      have powers : q.1^(n-i) = q.1^(n-h)*q.1^(h-i) := by rw [← pow_add]; congr 1; omega
      rw [powers, mul_left_comm]
      exact fun eq => hsep (mul_left_cancel₀ (pow_ne_zero _ hq) eq)
    · filter_upwards [continuous.eventually_ne hcentral] with q hsep hq
      rw [mul_comm (c i)]
      exact fun eq => hsep (mul_left_cancel₀ (pow_ne_zero _ hq) eq)
    · have hi' := mem_range.mp hi
      have hp : i-h ≠ 0 := by omega
      have ct : ContinuousAt (fun q : ℂ × ℂ => q.1^(i-h)*f q) (0,t) :=
        (continuousAt_fst.pow _).mul continuous
      have sep := ct.eventually_ne (y := c i) (by simpa [zero_pow hp] using (hc i hi').symm)
      filter_upwards [sep] with q hsep hq
      have powers : q.1^(n-h) = q.1^(n-i)*q.1^(i-h) := by rw [← pow_add]; congr 1; omega
      rw [powers,mul_assoc,mul_comm (c i)]
      exact fun eq => hsep (mul_left_cancel₀ (pow_ne_zero _ hq) eq)
  filter_upwards [(eventually_all_finset (range n)).2 avoids] with q avoid hq
  exact fun i hi => avoid i (mem_range.mpr hi) hq

/-- After undoing the scale, the branch is an actual zero of F-tA for
all nearby nonzero τ. The limiting zero avoids each of the normalized
fixed nodes, including its own. -/
theorem exists_pencil_branch {n s h : ℕ} (hh : h < n) (Z c : ℕ → ℂ) (γ t : ℂ)
    (hc : ∀ j < n, c j ≠ 0) (hd : Z h ≠ Z (h+1)) (ht : t ≠ Z h) (ht' : t ≠ Z (h+1)) :
    ∃ f : ℂ × ℂ → ℂ, f (0,t) = rootLimit (c h) (Z h) (Z (h+1)) t ∧
      ContDiffAt ℂ 1 f (0,t) ∧
      (∀ᶠ q : ℂ × ℂ in 𝓝 (0,t), q.1 ≠ 0 →
        (pencilPoly n s Z c γ q.1 q.2).IsRoot (q.1^(n-h)*f q)) := by
  obtain ⟨f,hf,hs,he,_⟩ := exists_normalized_branch (s := s) hh Z c γ t hc ht ht'
  refine ⟨f,hf,hs,?_⟩
  have hzero : f (0,t) ≠ 0 := by
    rw [hf]
    exact div_ne_zero (mul_ne_zero (hc h hh) (sub_ne_zero.mpr ht)) (sub_ne_zero.mpr ht')
  have hcentral : f (0,t) ≠ c h := by
    rw [hf, rootLimit, ne_eq, div_eq_iff (sub_ne_zero.mpr ht')]
    intro bad
    exact hd (by linear_combination -(mul_left_cancel₀ (hc h hh) bad))
  filter_upwards [he,scaled_avoids_nodes hh hc hs.continuousAt hzero hcentral] with q root avoid hq
  exact (normalized_iff_pencil s hh Z c γ q.2 (f q) hq (avoid hq)).mp root

end Waterdrop.Pencil
