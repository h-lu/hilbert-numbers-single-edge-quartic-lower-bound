module

public import Waterdrop.Pencil.NumeratorBlocks
public import Waterdrop.Lens.GraphSpeed

/-! Apply the three graph interpolation budgets to the squared norm of the
same rational pencil and cutoff as the bottom period comparison. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange ResidueWeights Projection RealAxis Lens.SpeedBarrier
open scoped Polynomial

theorem actual_speed_coefficients {n s : ℕ} (hs : 0<s) (η : ℝ) {γ : ℝ} (hg : 0<γ) (τ : ℝ)
    (M : ℕ) (Sb : ℚ[X][X])
    (read : ∀ x t : ℝ, evalRat Sb x t=Complex.normSq ((pencilAt n s η γ τ t).eval ((M*x:ℝ):ℂ))) :
    (∀ i : Fin 3, (Sb.coeff i).natDegree≤J n s i) ∧
    ∀ x u v : ℝ, form (((Sb.coeff 0).map (Rat.castHom ℝ)).eval x) (((Sb.coeff 1).map (Rat.castHom ℝ)).eval x)
      (((Sb.coeff 2).map (Rat.castHom ℝ)).eval x) u v =
      Complex.normSq ((u:ℂ)*(fixedPoly n s η γ τ).eval ((M*x:ℝ):ℂ)-
        (v:ℂ)*(nodePolynomial n τ).eval ((M*x:ℝ):ℂ)) := by
  let A := nodal (Finset.range n) (fixedNode n τ)
  let F := fixedPoly n s η γ τ
  let ρ := Rat.castHom ℝ
  have nodes : nodePolynomial n τ=lift A := (lift_nodal ..).symm
  have full : Sb.map (mapRingHom ρ)=scaleSpace (M:ℝ) (speed A F) := by
    apply ext_on_plane
    intro x t
    rw [read_scaleSpace,read_speed]
    change evalRat Sb x t=_
    rw [read,pencilAt_eq_linear,eval_sub,eval_mul,eval_C,nodes,eval_lift]
  have coeff (i : ℕ) : (Sb.coeff i).map ρ=((speed A F).coeff i).comp (C (M:ℝ)*X) := by
    simpa only [coeff_map,coe_mapRingHom,scaleSpace,coe_compRingHom_apply] using
      congrArg (fun P : ℝ[X][X] => P.coeff i) full
  constructor
  · intro i
    have fd := (fixedPoly_imag_degree (n := n) hs η hg.ne' τ).1
    have b := (Projection.speed_coefficients (A := A) (by simp [A,natDegree_nodal] : A.natDegree≤n) fd.le i).1
    rw [← natDegree_map_eq_of_injective ρ.injective (Sb.coeff i),coeff]
    have d : (C (M:ℝ)*X).natDegree≤1 := (natDegree_C_mul_le ..).trans_eq natDegree_X
    exact (natDegree_comp_le ..).trans ((Nat.mul_le_mul_left _ d).trans_eq (Nat.mul_one _) |>.trans b)
  · intro x u v
    change form (((Sb.coeff 0).map ρ).eval x) (((Sb.coeff 1).map ρ).eval x) (((Sb.coeff 2).map ρ).eval x) u v=_
    rw [coeff,coeff,coeff,eval_comp,eval_comp,eval_comp,nodes,eval_lift]
    simp [speed,quadratic_coeff,form,F,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
    ring

theorem admissible_graph_speed {D m : ℕ} {region : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m region rule=true) (η : ℝ) {γ : ℝ} (hg : 0<γ) (τ : ℝ)
    (M : ℕ) (Sb : ℚ[X][X]) :
    let A := Allocation.parameters D m region rule
    let n := A.n.toNat
    let s := A.s.toNat
    (∀ x t : ℝ, evalRat Sb x t=Complex.normSq ((pencilAt n s η γ τ t).eval ((M*x:ℝ):ℂ))) →
    ∃ C > (0:ℝ), ∀ α : ℚ, 0<α → α≤1 → Nonempty (GraphSpeed m A.r.toNat (m+1) (fun i => Sb.coeff i) α C) := by
  intro A n s read
  have dom := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have hm : 2 ≤ m := dom.1
  have ev : Even m := Nat.even_iff.mpr dom.2.1
  have regionBound : region.nu*(m:ℤ)≤A.r := dom.2.2.1
  have rmin : (m:ℤ)≤A.r := by cases region <;> dsimp only [Region.nu] at regionBound <;> omega
  have nn : 2≤A.n := dom.2.2.2.2.1
  have hs : 0 < s := admissible_tail_positive ok
  have ns : (n:ℤ)=A.n := by dsimp [n]; omega
  have ss : (s:ℤ)=A.s := by dsimp [s] at hs ⊢; omega
  apply graph_speed (n := n) (s := s) hm ev (by omega) _ (actual_speed_coefficients hs η hg τ M Sb read).1
  intro i
  have hc := (admissible_capacities ok i).2.2.2
  have ib := i.isLt
  let a := 2-(i:ℕ)
  have cast : (a:ℤ)=2-(i:ℤ) := by dsimp [a]; omega
  have nneg : 0≤(2-(i:ℤ))*((m:ℤ)+1) := mul_nonneg (by omega) (by positivity)
  have ds : (A.r+(2-(i:ℤ))*((m:ℤ)+1)).toNat=A.r.toNat+a*(m+1) := by
    apply Int.ofNat_inj.mp
    push_cast [cast,Int.toNat_of_nonneg (by omega : 0≤A.r),Int.toNat_of_nonneg (by omega : 0≤A.r+(2-(i:ℤ))*((m:ℤ)+1))]
    rfl
  change 2*A.n+(2-(i:ℤ))*A.s+2≤(capacity m (A.r+(2-(i:ℤ))*((m:ℤ)+1)).toNat:ℤ) at hc
  rw [ds,← ns,← ss,← cast] at hc
  exact_mod_cast hc

end Waterdrop.Pencil
