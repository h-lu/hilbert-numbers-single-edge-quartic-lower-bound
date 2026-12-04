module

public import Waterdrop.Lens.EnergyDegree
public import Waterdrop.Lens.SpeedTrace

/-! Appendix E.1 for the chord-blended quadratic speed. On the chord the
energy vanishes, so the high coefficient can be computed before substituting
the energy scale. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.SpeedBarrier
open ChordExtension BottomTrace
open scoped Polynomial

def chordBlocks (ξ ℓ : ℚ) : Fin 3 → Plane :=
  ![1+(MvPolynomial.C ξ*MvPolynomial.X 0)^2,
    -2*(MvPolynomial.C ξ*MvPolynomial.X 0)*MvPolynomial.C ℓ,MvPolynomial.C (ℓ^2)]

theorem chord_block_degree (ξ ℓ : ℚ) (i : Fin 3) :
    (chordBlocks ξ ℓ i).totalDegree≤2-i.val := by
  have linear := degree_scale ξ (MvPolynomial.X (0:Fin 2))
  have bound : (MvPolynomial.C ξ * MvPolynomial.X 0 : Plane).totalDegree≤1 :=
    linear.trans (by simp)
  fin_cases i
  · apply (MvPolynomial.totalDegree_add ..).trans (max_le (by simp) _)
    exact (MvPolynomial.totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left 2 bound)
  · change ((-2:Plane)*(MvPolynomial.C ξ*MvPolynomial.X 0)*MvPolynomial.C ℓ).totalDegree≤1
    apply (MvPolynomial.totalDegree_mul ..).trans
    simp only [MvPolynomial.totalDegree_C,Nat.add_zero]
    have cn : (MvPolynomial.C (-2:ℚ) : Plane)=-2 := by rw [map_neg,map_ofNat]
    rw [← cn]
    exact (degree_scale ..).trans bound
  · change (MvPolynomial.C (ℓ^2) : Plane).totalDegree ≤ 0
    rw [MvPolynomial.totalDegree_C]

theorem chord_quadratic (ξ ℓ : ℚ) :
    (ChordKernel.chordSpeed ξ ℓ).map includeSpace=quadraticFamily (chordBlocks ξ ℓ) := by
  simp [ChordKernel.chordSpeed,quadraticFamily,Projection.quadratic,chordBlocks,
    ← Polynomial.C_mul_X_pow_eq_monomial,includeSpace]
  rw [show Polynomial.C (2:Plane)=2 by exact map_ofNat _ _]
  ring

def blendedBlocks (p : Parameters) (k ν : ℕ) (U : Fin 3 → Plane) (ξ ℓ : ℚ) (i : Fin 3) :=
  U i+scale k (p.Δ^ν)*chordBlocks ξ ℓ i

theorem blended_quadratic (p : Parameters) (k ν : ℕ) (U : Fin 3 → Plane) (ξ ℓ : ℚ) :
    extend k ν p.Δ (quadraticFamily U) (ChordKernel.chordSpeed ξ ℓ)=
      quadraticFamily (blendedBlocks p k ν U ξ ℓ) := by
  rw [extend,chord_quadratic]
  simp [quadraticFamily,Projection.quadratic,blendedBlocks,scale,
    ← Polynomial.C_mul_X_pow_eq_monomial,mul_add,add_mul]
  ring

theorem quadratic_eval (U : Fin 3 → Plane) (w : Plane) :
    (quadraticFamily U).eval w=U 0+U 1*w+U 2*w^2 := by
  simp [quadraticFamily,Projection.quadratic]

theorem chord_summand_degree (p : Parameters) (hm : 1≤p.m) (hd : p.d≤p.m)
    (k ν : ℕ) (ξ ℓ : ℚ) (i : Fin 3) :
    (scale (k:ℚ) (p.Δ^ν)*chordBlocks ξ ℓ i).totalDegree≤ν*p.m+(2-i.val) := by
  exact (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add ((degree_scale ..).trans
    ((MvPolynomial.totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (p.degree_gap_energy hm hd).1)))
    (chord_block_degree ..))

theorem radial_chord_coeff (p : Parameters) :
    (onChord (radialPoly p)).coeff 2=1+(slope p.α p.m*p.α)^2 := by
  have dy := (chord_degree p.Y).trans (degree_coordinates p).2.1
  have top := (along_affine_coeffs p 1 0).2
  rw [← chord_eq_along] at top
  have sq := Polynomial.coeff_pow_of_natDegree_le (m:=2) dy
  have readX : onChord (MvPolynomial.X 0)=Polynomial.X := by simp [onChord]
  simp only [radialPoly,map_add,map_one,map_pow,readX,Polynomial.coeff_add]
  change (onChord p.Y ^ 2).coeff 2=(onChord p.Y).coeff 1^2 at sq
  rw [sq,top]
  norm_num [Polynomial.coeff_one]

/-- The same three blocks used for positivity retain the mixed-slot saving.
The last equality identifies the positive top coefficient on y=0. -/
theorem substituted_speed_degrees (p : Parameters) (hm : 2≤p.m) (hd : p.d≤p.m)
    {r ν : ℕ} (even : Even r) (fits : ν*p.m≤r) (ρ : ℚ) (rp : 0<ρ) (N k : ℕ)
    (V : Fin 3 → Plane) (cost : ∀ i, (V i).totalDegree≤r+(2-i.val)*(p.m+1)-1) (ξ ℓ σ : ℚ) :
    let E := p.m+1
    let ds := r+2*E
    let U := extendedBlock p r E ν ρ N V
    let W := blendedBlocks p k ν U ξ ℓ
    let S := extend k ν p.Δ (quadraticFamily U) (ChordKernel.chordSpeed ξ ℓ)
    let w := MvPolynomial.C σ⁻¹*p.H
    (∀ i, (W i).totalDegree≤r+(2-i.val)*E-(if i=1 then 1 else 0)) ∧
    (W 1*w).totalDegree≤ds-1 ∧ (onChord (S.eval w)).coeff ds=ρ*(1+(slope p.α p.m*p.α)^2)^(ds/2) ∧
    (S.eval w).totalDegree=ds := by
  intro E ds U W S w
  have ub (i) := extended_degree p ρ N V cost (by omega) fits i
  have cb (i) := chord_summand_degree p (by omega) hd k ν ξ ℓ i
  have budgets (i) : (W i).totalDegree≤r+(2-i.val)*E-(if i=1 then 1 else 0) := by
    apply (MvPolynomial.totalDegree_add ..).trans (max_le _ _)
    · by_cases h : i=1
      · subst i
        simpa [U,extendedBlock,E] using
          (degree_substitute (degree_coordinates p).1 (degree_coordinates p).2.1 (V 1)).trans (cost 1)
      · simpa [h,E] using ub i
    · have h := cb i
      fin_cases i <;> simp [E] at h ⊢ <;> omega
  have wbound : w.totalDegree≤E := (degree_scale ..).trans (p.degree_gap_energy (by omega) hd).2
  have c₀ := budgets 0
  have c₁ := budgets 1
  have c₂ := budgets 2
  simp at c₀ c₁ c₂
  have mixed := (MvPolynomial.totalDegree_mul (W 1) w).trans (Nat.add_le_add c₁ wbound)
  have w₂ := (MvPolynomial.totalDegree_pow w 2).trans (Nat.mul_le_mul_left 2 wbound)
  have high := (MvPolynomial.totalDegree_mul (W 2) (w^2)).trans (Nat.add_le_add c₂ w₂)
  have expansion : S.eval w=W 0+W 1*w+W 2*w^2 := by rw [show S=quadraticFamily W from blended_quadratic ..,quadratic_eval]
  have upper : (S.eval w).totalDegree≤ds := by
    rw [expansion]
    apply (MvPolynomial.totalDegree_add ..).trans (max_le ((MvPolynomial.totalDegree_add ..).trans (max_le c₀ _)) _)
    all_goals dsimp [ds,E] at *; omega
  have zero : onChord w=0 := by simp [w,Parameters.H,onChord]
  have restricted : onChord (S.eval w)=onChord (W 0) := by simp [expansion,zero]
  have low (P : Plane) (h : P.totalDegree<ds) : (onChord P).coeff ds=0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((chord_degree P).trans_lt h)
  have base := (degree_substitute (degree_coordinates p).1 (degree_coordinates p).2.1 (V 0)).trans (cost 0)
  have gap := (degree_scale (N:ℚ) (gapPoly p^ν)).trans ((MvPolynomial.totalDegree_pow ..).trans
    (Nat.mul_le_mul_left _ (degree_gap p (by omega))))
  have b0 := low _ (lt_of_le_of_lt base (by simp [ds,E]))
  have g0 := low _ (lt_of_le_of_lt gap (by dsimp [ds,E]; omega))
  have c0 := low _ (lt_of_le_of_lt (cb 0) (by simp [ds,E]; omega))
  have rad := Polynomial.coeff_pow_of_natDegree_le (m:=ds/2)
    ((chord_degree (radialPoly p)).trans (degree_radial p))
  have idx : ds/2*2=ds := by obtain ⟨j,h⟩ := even; dsimp [ds]; omega
  rw [idx,radial_chord_coeff] at rad
  have scalar (q : ℚ) (P : Plane) : onChord (scale q P)=Polynomial.C q*onChord P := by simp [scale,onChord]
  have head : (onChord (S.eval w)).coeff ds=ρ*(1+(slope p.α p.m*p.α)^2)^(ds/2) := by
    rw [restricted]
    change (onChord (extendedBlock p r E ν ρ N V 0+_)).coeff ds=_
    simp only [extendedBlock,show (0:Fin 3)≠1 by decide,ite_false,Fin.val_zero,Nat.sub_zero,
      map_add,Polynomial.coeff_add,b0,g0,c0,zero_add,add_zero]
    rw [scalar,map_pow,Polynomial.coeff_C_mul]
    exact congrArg (ρ*·) rad
  refine ⟨budgets,mixed.trans (by dsimp [ds,E]; omega),head,le_antisymm upper ?_⟩
  have pos : 0<(onChord (S.eval w)).coeff ds := by rw [head]; positivity
  exact (Polynomial.le_natDegree_of_ne_zero pos.ne').trans (chord_degree _)

end Waterdrop.Lens.SpeedBarrier
