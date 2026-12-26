module

public import Waterdrop.Lens.RegionalSpeed

/-! Rational substitution of the physical affine coordinates, the radial
term and the regional gap term. The spatial bounds survive substitution. -/

@[expose] public noncomputable section
namespace Waterdrop.Lens.SpeedBarrier
open ChordExtension BottomTrace MvPolynomial Finset
open scoped Polynomial

def substitute (Z Y : Plane) : Plane →+* Plane := eval₂Hom C ![Z,Y]

theorem point_substitute (Z Y F : Plane) (x y : ℝ) :
    point x y (substitute Z Y F)=point (point x y Z) (point x y Y) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [substitute,point]
  | add P Q a b => simp only [map_add,a,b]
  | mul_X P i h =>
    rw [map_mul,map_mul,map_mul,h]
    congr 1
    have cases : i=0 ∨ i=1 := by omega
    rcases cases with rfl|rfl <;> simp [substitute,point]

theorem degree_substitute {Z Y : Plane} (z : Z.totalDegree≤1) (y : Y.totalDegree≤1) (F : Plane) :
    (substitute Z Y F).totalDegree≤F.totalDegree := by
  conv_lhs => rw [F.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro v hv
  have deg := MvPolynomial.le_totalDegree hv
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at deg
  simp only [substitute,eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  apply (degree_scale ..).trans
  apply (totalDegree_mul ..).trans
  exact (Nat.add_le_add ((totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ z).trans_eq (Nat.mul_one _)))
    ((totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ y).trans_eq (Nat.mul_one _)))).trans deg

def radialPoly (p : Parameters) : Plane := 1+MvPolynomial.X 0^2+p.Y^2
def gapPoly (p : Parameters) : Plane := p.Y-p.z^p.m

theorem degree_radial (p : Parameters) : (radialPoly p).totalDegree≤2 := by
  apply (totalDegree_add ..).trans (max_le _ _)
  · apply (totalDegree_add ..).trans (max_le _ _) <;> simp
  · exact (totalDegree_pow ..).trans (by have := (degree_coordinates p).2.1; omega)

theorem degree_gap (p : Parameters) (hm : 1≤p.m) : (gapPoly p).totalDegree≤p.m := by
  apply (totalDegree_sub ..).trans (max_le ((degree_coordinates p).2.1.trans hm) _)
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ (degree_coordinates p).1).trans_eq (Nat.mul_one _))

/-- The three rational coefficients of the base speed before chord blending. -/
def extendedBlock (p : Parameters) (r E ν : ℕ) (ρ : ℚ) (N : ℕ) (U : Fin 3 → Plane) (i : Fin 3) : Plane :=
  let G := substitute p.z p.Y (U i)
  if i=1 then G else G+scale ρ (radialPoly p^((r+(2-i.val)*E)/2))+scale N (gapPoly p^ν)

theorem extended_degree (p : Parameters) {r E ν : ℕ} (ρ : ℚ) (N : ℕ) (U : Fin 3 → Plane)
    (cost : ∀ i, (U i).totalDegree≤r+(2-i.val)*E-1) (hm : 1≤p.m) (fits : ν*p.m≤r) (i : Fin 3) :
    (extendedBlock p r E ν ρ N U i).totalDegree≤r+(2-i.val)*E := by
  let d := r+(2-i.val)*E
  have base := (degree_substitute (degree_coordinates p).1 (degree_coordinates p).2.1 (U i)).trans (cost i)
  have rad := (degree_scale ρ (radialPoly p^(d/2))).trans ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (degree_radial p)))
  have gap := (degree_scale (N:ℚ) (gapPoly p^ν)).trans ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (degree_gap p hm)))
  dsimp only [extendedBlock]
  split_ifs
  · exact base.trans (Nat.sub_le _ _)
  · apply (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans (max_le _ _)) _)
    all_goals change _≤d; dsimp only [d] at *; omega

def blockValue (m r E ν : ℕ) (ρ : ℝ) (N : ℕ) (U : Fin 3 → Plane) (i : Fin 3) (x z Y : ℝ) :=
  let g := point z Y (U i)
  if i=1 then g else g+ρ*(radial x Y)^((r+(2-i.val)*E)/2)+(N:ℝ)*(Y-z^m)^ν

theorem point_extended (p : Parameters) (r E ν : ℕ) (ρ : ℚ) (N : ℕ) (U : Fin 3 → Plane) (i : Fin 3) (x y : ℝ) :
    point x y (extendedBlock p r E ν ρ N U i)=blockValue p.m r E ν ρ N U i x (point x y p.z) (point x y p.Y) := by
  simp only [extendedBlock,blockValue]
  split_ifs <;> simp [point_substitute,point_scale,radialPoly,gapPoly,radial,PlaneBounds.point_X₀]

theorem base_positive {m r E : ℕ} (hm : 2≤m) (hr : m≤r) (er : Even r) (region : Region)
    (P : Fin 3 → ℚ[X]) {α ρ : ℚ} (ha : 0<α) (cap : α≤1) (hp : 0<ρ) {C : ℝ}
    (G : GraphSpeed m r E P α C)
    (nn : ∀ x u v : ℝ, 0≤form (((P 0).map (Rat.castHom ℝ)).eval x) (((P 1).map (Rat.castHom ℝ)).eval x)
      (((P 2).map (Rat.castHom ℝ)).eval x) u v) :
    ∃ N : ℕ, 0<N ∧ ∀ d : ℕ, ∀ θ : ℚ,
      let p := Parameters.mk m d α θ
      let S := extendedBlock p r E region.nu.toNat ρ N G.U
      ∀ x y u v : ℝ, u^2+v^2>0 → (region=.closedLens → (point x y p.z)^m≤point x y p.Y) →
        0<form (point x y (S 0)) (point x y (S 1)) (point x y (S 2)) u v := by
  let ds := fun i : Fin 3 => r+(2-i.val)*E
  have a : ds 0=r+2*E := by simp [ds]
  have b : ds 1=r+E := by simp [ds]
  have c : ds 2=r := by simp [ds]
  have h := regional_positive region G.U ds G.cost (fun i => by dsimp [ds]; omega)
    (by rw [a,b,c]; omega) (a ▸ er.add (even_two_mul E)) (c ▸ er)
    (by exact_mod_cast ha : 0<(α:ℝ)) (by exact_mod_cast cap) (by exact_mod_cast hp : 0<(ρ:ℝ))
    (fun x u v => (nn x u v).trans (G.majorizes x u v))
  obtain ⟨N,hN,pos⟩ := h
  refine ⟨N,hN,?_⟩
  intro d θ p S x y u v uv reg
  have z : point x y p.z=1+(α:ℝ)*x := by simp [p,Parameters.z,point]
  dsimp only [S]
  simp only [point_extended,blockValue,z,show (0:Fin 3)≠1 by decide,show (2:Fin 3)≠1 by decide,ite_false,ite_true]
  exact pos x (point x y p.Y) u v uv (by rwa [← z])

end Waterdrop.Lens.SpeedBarrier
