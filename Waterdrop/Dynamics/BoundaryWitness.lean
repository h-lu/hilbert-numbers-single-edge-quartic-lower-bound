module

public import Waterdrop.Dynamics.PhysicalCoordinates
public import Waterdrop.Pencil.RealizedBoundary
public import Waterdrop.Pencil.AllocatedDegrees

@[expose] public section

/-! Statement-level positivity of the rational field after energy substitution,
and an existential witness for the simple zeros of its independent-input
boundary integral at every degree. -/

noncomputable section
namespace Waterdrop
open Polynomial Set Filter Lens Hilbert16Target
open scoped Polynomial Topology

namespace Lens.ChordExtension

def atEnergy (p : Parameters) (σ : ℚ) (A : ChordExtension.Family) : QPoly :=
  A.eval (MvPolynomial.C σ⁻¹*p.H)

def energyFamily (p : Parameters) (σ : ℚ) (a b S : ChordExtension.Family) : Waterdrop.Family :=
  ⟨p.H,atEnergy p σ S,-atEnergy p σ b,atEnergy p σ a⟩

theorem read_atEnergy (p : Parameters) (σ : ℚ) (A : ChordExtension.Family) (z : Hilbert16Target.Plane) :
    atPoint (atEnergy p σ A) z=atInput (z 0) (z 1) (atPoint p.H z/(σ:ℝ)) A := by
  rw [atPoint_eq_point,atPoint_eq_point]
  induction A using Polynomial.induction_on' with
  | add A B a b => simpa only [atEnergy,eval_add,map_add] using congrArg₂ (·+·) a b
  | monomial i a => simp [atEnergy,atInput,point,div_eq_mul_inv,mul_comm]

theorem speedPositive_atEnergy {r : Region} {p : Parameters} (σ : ℚ) (a b S : ChordExtension.Family)
    (smooth : ContinuousOn (bottomGraph p.m p.d p.α p.θ) (Icc (-1:ℝ) 1))
    (positive : ∀ x y t : ℝ, Pencil.speedRegion r p x y → 0<atInput x y t S) :
    SpeedPositive (energyFamily p σ a b S) r (bottomGraph p.m p.d p.α p.θ) := by
  cases r with
  | plane =>
    intro z
    rw [show (energyFamily p σ a b S).S=atEnergy p σ S from rfl,read_atEnergy]
    exact positive _ _ _ (fun h => by cases h)
  | closedLens =>
    intro z hz
    rw [show (energyFamily p σ a b S).S=atEnergy p σ S from rfl,read_atEnergy]
    exact positive _ _ _ (fun _ => closed_lens_coordinates smooth hz)

end Lens.ChordExtension

/-- Additional small-deformation conclusions can be imposed before selecting
the rational deformation shared by the speed and both boundary edges. -/
theorem Pencil.guarantee_graded_boundary_for_row (r : Region) (Q : Lens.Parameters → Prop)
    (smallQ : ∀ m : ℕ, 2 ≤ m → Even m → ∀ α : ℚ, 0<α → α<1 →
      ∃ T>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<T → Q ⟨m,((m:ℤ)+1-r.nu).toNat,α,θ⟩)
    (D : ℕ) (hD : 12≤D) :
    ∃ p : Lens.Parameters, 0<p.α ∧ 0<p.θ ∧ Q p ∧ ∃ a b S : Lens.ChordExtension.Family,
      Pencil.RawDegrees D r p a b S ∧
      (∀ x y t : ℝ, Pencil.speedRegion r p x y → 0<Lens.ChordExtension.atInput x y t S) ∧
      (∀ σ : ℚ, 0<σ → SpeedPositive (Lens.ChordExtension.energyFamily p σ a b S) r
        (Lens.bottomGraph p.m p.d p.α p.θ)) ∧
      let f := Pencil.boundaryRead p a b S
      ∃ v : Fin (Allocation.guarantee D r) → ℝ, Function.Injective v ∧
        ∀ i, v i∈Ioo 0 (1/2:ℝ) ∧ f (v i)=0 ∧ deriv f (v i)≠0 := by
  obtain ⟨m,rule,ok,count,row⟩ := Pencil.guarantee_same_field_crossings D hD r (show 0<(1:ℝ) by norm_num)
  obtain ⟨η,γ,τ,K,R,c,G,v,inj,zeros,B,M,hm,Vb,Sb,Q,hv,hs,chord,realized⟩ := row
  obtain ⟨α₀,ap,allα⟩ := realized
  obtain ⟨α,pos,small⟩ := exists_rat_btwn (lt_min ap zero_lt_one)
  have ha : 0<α := by exact_mod_cast pos
  have cap : α<1 := by exact_mod_cast (lt_min_iff.mp small).2
  obtain ⟨T,tp,allθ⟩ := allα α ha (lt_min_iff.mp small).1
  have dm : 2 ≤ m := (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
  let d := ((m:ℤ)+1-r.nu).toNat
  obtain ⟨T',tp',geo⟩ := Lens.graph_geometry dm d ha cap
  have even : Even m := Nat.even_iff.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2.1
  obtain ⟨TQ,qp,extra⟩ := smallQ m dm even α ha cap
  obtain ⟨TE,ep,keep⟩ := Lens.small_noncanceling m d ha
  obtain ⟨θ,ht,close'⟩ := exists_rat_btwn (lt_min (lt_min tp (lt_min tp' qp)) ep)
  obtain ⟨close,top⟩ := lt_min_iff.mp close'
  have θp : 0<θ := by exact_mod_cast ht
  let p : Lens.Parameters := ⟨m,d,α,θ⟩
  obtain ⟨a,b,U,cost,trunc,_,⟨ρ,rp,N,V,blocks,vcost⟩,weights⟩ := allθ θ θp (lt_min_iff.mp close).1
  obtain ⟨k,_,positive,_,_,v',inject,loc⟩ := weights.exists
  let A := Lens.ChordExtension.extend k r.nu.toNat p.Δ a (C chord.profile)
  let S := Lens.ChordExtension.extend k r.nu.toNat p.Δ (Lens.SpeedBarrier.quadraticFamily U)
    (ChordKernel.chordSpeed chord.ξ chord.ℓ)
  have smooth : ContinuousOn (Lens.bottomGraph p.m p.d p.α p.θ) (Icc (-1:ℝ) 1) :=
    fun x hx => ((geo θ θp (lt_min_iff.mp (lt_min_iff.mp close).2).1).1 x hx).1.continuousAt.continuousWithinAt
  have hd : p.d ≤ m := by change ((m:ℤ)+1-r.nu).toNat ≤ m; cases r <;> simp [Region.nu]
  have ledger : Pencil.RawDegrees D r p A b S := by
    dsimp only [A,S]
    rw [blocks]
    exact Pencil.allocated_raw_degrees ok p rfl hd ha (keep θ θp top) a b V ρ rp N k
      chord.ξ chord.ℓ chord.profile cost trunc vcost chord.degree
  refine ⟨p,ha,θp,extra θ θp (lt_min_iff.mp (lt_min_iff.mp close).2).2,A,b,S,ledger,positive,fun σ _ => Lens.ChordExtension.speedPositive_atEnergy σ A b S smooth positive,?_⟩
  have card := congrArg Int.toNat count
  simp only [Int.toNat_natCast] at card
  let j := Fin.cast card.symm
  refine ⟨v' ∘ j,inject.comp (Fin.cast_injective _),?_⟩
  intro i
  have h := loc (j i)
  have e := B.endpoints (j i)
  exact ⟨⟨e.1.trans h.1.1,h.1.2.trans e.2.2.2⟩,h.2⟩

/-- Projection to the two positive physical edge readouts. -/
theorem Pencil.guarantee_graded_boundary_witness_with (Q : Lens.Parameters → Prop)
    (smallQ : ∀ m : ℕ, 2 ≤ m → ∀ (d : ℕ) (α : ℚ), 0<α → α<1 →
      ∃ T>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<T → Q ⟨m,d,α,θ⟩)
    (D : ℕ) (hD : 12≤D) (r : Region) :
    ∃ p : Lens.Parameters, 0<p.α ∧ 0<p.θ ∧ Q p ∧ ∃ a b S : Lens.ChordExtension.Family,
      Pencil.RawDegrees D r p a b S ∧
      (∀ x y t : ℝ, Pencil.speedRegion r p x y → 0<Lens.ChordExtension.atInput x y t S) ∧
      (∀ σ : ℚ, 0<σ → SpeedPositive (Lens.ChordExtension.energyFamily p σ a b S) r
        (Lens.bottomGraph p.m p.d p.α p.θ)) ∧
      let f := Pencil.boundaryRead p a b S
      ∃ v : Fin (Allocation.guarantee D r) → ℝ, Function.Injective v ∧
        ∀ i, v i∈Ioo 0 (1/2:ℝ) ∧ f (v i)=0 ∧ deriv f (v i)≠0 :=
  guarantee_graded_boundary_for_row r Q (fun m hm _ α => smallQ m hm _ α) D hD

theorem Pencil.guarantee_independent_boundary_witness_with (Q : Lens.Parameters → Prop)
    (smallQ : ∀ m : ℕ, 2 ≤ m → ∀ (d : ℕ) (α : ℚ), 0<α → α<1 →
      ∃ T>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<T → Q ⟨m,d,α,θ⟩)
    (D : ℕ) (hD : 12≤D) (r : Region) :
    ∃ p : Lens.Parameters, 0<p.α ∧ 0<p.θ ∧ Q p ∧ ∃ a b S : Lens.ChordExtension.Family,
      (∀ x y t : ℝ, Pencil.speedRegion r p x y → 0<Lens.ChordExtension.atInput x y t S) ∧
      (∀ σ : ℚ, 0<σ → SpeedPositive (Lens.ChordExtension.energyFamily p σ a b S) r
        (Lens.bottomGraph p.m p.d p.α p.θ)) ∧
      let f := Pencil.boundaryRead p a b S
      ∃ v : Fin (Allocation.guarantee D r) → ℝ, Function.Injective v ∧
        ∀ i, v i∈Ioo 0 (1/2:ℝ) ∧ f (v i)=0 ∧ deriv f (v i)≠0 := by
  obtain ⟨p,ha,ht,q,a,b,S,_,rest⟩ := Pencil.guarantee_graded_boundary_witness_with Q smallQ D hD r
  exact ⟨p,ha,ht,q,a,b,S,rest⟩

/-- Additional small-deformation conclusions can be imposed before selecting
the rational deformation shared by the speed and both boundary edges. -/
theorem Pencil.guarantee_boundary_witness_with (Q : Lens.Parameters → Prop)
    (smallQ : ∀ m : ℕ, 2 ≤ m → ∀ (d : ℕ) (α : ℚ), 0<α → α<1 →
      ∃ T>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<T → Q ⟨m,d,α,θ⟩)
    (D : ℕ) (hD : 12≤D) (r : Region) :
    ∃ p : Lens.Parameters, 0<p.α ∧ 0<p.θ ∧ Q p ∧ ∃ a b S : Lens.ChordExtension.Family,
      (∀ σ : ℚ, 0<σ → SpeedPositive (Lens.ChordExtension.energyFamily p σ a b S) r
        (Lens.bottomGraph p.m p.d p.α p.θ)) ∧
      let f := Pencil.boundaryRead p a b S
      ∃ v : Fin (Allocation.guarantee D r) → ℝ, Function.Injective v ∧
        ∀ i, v i∈Ioo 0 (1/2:ℝ) ∧ f (v i)=0 ∧ deriv f (v i)≠0 := by
  obtain ⟨p,ha,ht,q,a,b,S,_,pos,crossings⟩ := Pencil.guarantee_independent_boundary_witness_with Q smallQ D hD r
  exact ⟨p,ha,ht,q,a,b,S,pos,crossings⟩

/-- Every degree and region has a concrete rational choice of lens and
field coefficients common to the full boundary count. Any positive rational
energy scale preserves the exact positivity predicate of Theorem 1.1. -/
theorem Pencil.guarantee_boundary_witness (D : ℕ) (hD : 12≤D) (r : Region) :
    ∃ p : Lens.Parameters, 0<p.α ∧ 0<p.θ ∧ ∃ a b S : Lens.ChordExtension.Family,
      (∀ σ : ℚ, 0<σ → SpeedPositive (Lens.ChordExtension.energyFamily p σ a b S) r
        (Lens.bottomGraph p.m p.d p.α p.θ)) ∧
      let f := Pencil.boundaryRead p a b S
      ∃ v : Fin (Allocation.guarantee D r) → ℝ, Function.Injective v ∧
        ∀ i, v i∈Ioo 0 (1/2:ℝ) ∧ f (v i)=0 ∧ deriv f (v i)≠0 := by
  obtain ⟨p,hα,hθ,_,rest⟩ := Pencil.guarantee_boundary_witness_with (fun _ => True)
    (fun _ _ _ _ _ _ => ⟨1,zero_lt_one,fun _ _ _ => trivial⟩) D hD r
  exact ⟨p,hα,hθ,rest⟩

end Waterdrop
