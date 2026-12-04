module

public import Waterdrop.Lens.ExteriorSpeed
public import Waterdrop.Allocation.SpatialBudget

/-! Degree accounting for the actual numerator lifts, chord profile, and
speed of any admissible row, before any choice of energy scale. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Lens Lens.ChordExtension Lens.SpeedBarrier Lens.BottomTrace Allocation
open scoped Polynomial

structure RawDegrees (D : ℕ) (r : Region) (p : Parameters) (a b S : Family) : Prop where
  order : 2≤p.m
  energy : p.H.totalDegree=p.m+1
  partials : ∀ j : Fin 2, (MvPolynomial.pderiv j p.H).totalDegree=p.m
  speed_order : p.m<(evenDegree D).toNat
  speed : ∀ σ : ℚ, (S.eval (MvPolynomial.C σ⁻¹*p.H)).totalDegree=(evenDegree D).toNat-p.m
  mixed : ∀ σ : ℚ, (S.coeff 1*(MvPolynomial.C σ⁻¹*p.H)).totalDegree≤(evenDegree D).toNat-p.m-1
  numerators : ∀ σ : ℚ, let w := MvPolynomial.C σ⁻¹*p.H
    (a.eval w).totalDegree≤(numeratorBudget D r).toNat ∧ (b.eval w).totalDegree≤(numeratorBudget D r).toNat
  exterior : r=.plane → p.α≤1 → ∃ c>0, ∃ B>0, ∀ x y t : ℝ, B≤boxSize x y →
    c*(boxSize x y)^((evenDegree D).toNat-p.m)≤atInput x y t S
  radial : ∃ ρ : ℚ, 0<ρ ∧ ∀ σ : ℚ, let ds := (evenDegree D).toNat-p.m
    (onChord (S.eval (MvPolynomial.C σ⁻¹*p.H))).coeff ds=ρ*(1+(slope p.α p.m*p.α)^2)^(ds/2)

theorem numerator_eval_degree {D m : ℕ} {r : Region} {rule : Rule} (ok : admissible D m r rule=true)
    (P : Family) (H : Plane) (hH : H.totalDegree≤m+1) (σ : ℚ)
    (cost : ∀ j : Fin (rule.order+2), (P.coeff j).totalDegree≤spatialBudget D m r j)
    (trunc : ∀ j≥rule.order+2, P.coeff j=0) :
    (P.eval (MvPolynomial.C σ⁻¹*H)).totalDegree≤(numeratorBudget D r).toNat := by
  rw [Polynomial.eval_eq_sum]
  apply substituted_degree P.coeff H σ⁻¹ P.support _ _ hH
  intro j hj
  have nz := Polynomial.mem_support_iff.mp hj
  have lt : j<rule.order+2 := by by_contra! h; exact nz (trunc _ h)
  have bound := cost ⟨j,lt⟩
  have budget := (spatialBudget_spec ok (by omega : j≤rule.order+1)).2
  change (spatialBudget D m r j:ℤ)=numeratorBudget D r-(j:ℤ)*((m:ℤ)+1) at budget
  have id : (spatialBudget D m r j+j*(m+1):ℤ)=numeratorBudget D r := by linarith
  have n : spatialBudget D m r j+j*(m+1)=(numeratorBudget D r).toNat := by
    exact_mod_cast congrArg Int.toNat id
  exact n ▸ Nat.add_le_add_right bound _

theorem allocated_raw_degrees {D m : ℕ} {r : Region} {rule : Rule} (ok : admissible D m r rule=true)
    (p : Parameters) (order : p.m=m) (hd : p.d≤m) (ha : 0<p.α) (keep : Noncanceling p)
    (a b : Family) (V : Fin 3 → Plane) (ρ : ℚ) (rp : 0<ρ) (N k : ℕ) (ξ ℓ : ℚ) (profile : ℚ[X])
    (cost : ∀ j : Fin (rule.order+2), (a.coeff j).totalDegree≤spatialBudget D m r j ∧
      (b.coeff j).totalDegree≤spatialBudget D m r j)
    (trunc : ∀ j≥rule.order+2, a.coeff j=0 ∧ b.coeff j=0)
    (vcost : ∀ i, (V i).totalDegree≤(parameters D m r rule).r.toNat+(2-i.val)*(m+1)-1)
    (chord : profile.degree<((parameters D m r rule).b.toNat : WithBot ℕ)) :
    let U := extendedBlock p (parameters D m r rule).r.toNat (m+1) r.nu.toNat ρ N V
    RawDegrees D r p (extend k r.nu.toNat p.Δ a (Polynomial.C profile)) b
      (extend k r.nu.toNat p.Δ (quadraticFamily U) (ChordKernel.chordSpeed ξ ℓ)) := by
  subst m
  intro U
  let A := parameters D p.m r rule
  have dom := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have hm : 2≤p.m := dom.1
  have parity : p.m%2=0 := dom.2.1
  have room : r.nu*(p.m:ℤ)≤A.r := dom.2.2.1
  have mr : (p.m:ℤ)≤A.r := by cases r <;> dsimp [Region.nu] at room <;> omega
  have ar : A.r=2*((D:ℤ)/2)-3*(p.m:ℤ)-2 := rfl
  have even : Even A.r.toNat := Nat.even_iff.mpr (by omega)
  have fits : r.nu.toNat*p.m≤A.r.toNat := by cases r <;> norm_num [Region.nu] at room ⊢ <;> omega
  have ds : A.r.toNat+2*(p.m+1)=(evenDegree D).toNat-p.m := by unfold evenDegree; omega
  have hi : p.m<(evenDegree D).toNat := by unfold evenDegree; omega
  have degs := fun σ => substituted_speed_degrees p hm hd even fits ρ rp N k V vcost ξ ℓ σ
  obtain ⟨gap,energy,partials⟩ := p.energy_degrees hm hd ha keep
  refine ⟨hm,energy,partials,hi,fun σ => (degs σ).2.2.2.trans ds,?_,?_,?_,ρ,rp,?_⟩
  · intro σ
    rw [blended_quadratic]
    have coeff (W : Fin 3→Plane) : (quadraticFamily W).coeff 1=W 1 := by
      simp [quadraticFamily,Projection.quadratic,Polynomial.coeff_monomial]
    rw [coeff,← ds]
    exact (degs σ).2.1
  · intro σ w
    have ba := numerator_eval_degree ok a p.H energy.le σ (fun i => (cost i).1) (fun j hj => (trunc j hj).1)
    have bb := numerator_eval_degree ok b p.H energy.le σ (fun i => (cost i).2) (fun j hj => (trunc j hj).2)
    refine ⟨?_,bb⟩
    have bp : 0<A.b.toNat := by have h : (rule.order:ℤ)+1≤A.b := dom.2.2.2.2.2.2.2.1; omega
    have pro : profile.natDegree<A.b.toNat := by
      by_cases h : profile=0
      · simpa [h] using bp
      · exact (Polynomial.natDegree_lt_iff_degree_lt h).mpr chord
    have ab : A.b=numeratorBudget D r+1-r.nu*(p.m:ℤ) := rfl
    have budget : r.nu.toNat*p.m+profile.natDegree≤(numeratorBudget D r).toNat := by
      cases r <;> norm_num [Region.nu] at ab ⊢ <;> omega
    rw [extend,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.map_C,Polynomial.eval_C,Polynomial.eval_C]
    apply (MvPolynomial.totalDegree_add ..).trans (max_le ba _)
    apply (MvPolynomial.totalDegree_mul ..).trans
    exact (Nat.add_le_add ((degree_scale ..).trans ((MvPolynomial.totalDegree_pow ..).trans
      (Nat.mul_le_mul_left _ gap.le))) (RestrictionDegree.include_le 0 profile)).trans budget
  · rintro rfl cap
    have arpos : 0<A.r.toNat := by omega
    rw [← ds]
    exact exterior_speed p hm ha cap even arpos ρ rp N k ξ ℓ V vcost
  · intro σ
    dsimp only
    rw [← ds]
    exact (degs σ).2.2.1

end Waterdrop.Pencil
