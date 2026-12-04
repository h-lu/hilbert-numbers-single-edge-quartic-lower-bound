module

public import Waterdrop.Pencil.GraphSpeed
public import Waterdrop.Lens.BoundaryStability

/-! The two edges of one rational field, on every bracket of an admissible
row. The zeros counted here are zeros of the oriented boundary integral. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Set Filter RealAxis Lens Lens.ChordExtension Lens.BottomTrace Lens.SpeedBarrier PlanarDynamics
open scoped Polynomial Topology

theorem admissible_physical_speed {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule=true) (η : ℝ) {γ : ℝ} (hg : 0<γ) (τ : ℝ)
    (M : ℕ) (Sb : ℚ[X][X]) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let s := A.s.toNat
    let d := ((m:ℤ)+1-r.nu).toNat
    (∀ x t : ℝ, evalRat Sb x t=Complex.normSq ((pencilAt n s η γ τ t).eval ((M*x:ℝ):ℂ))) →
    (∀ x t : ℝ, form (((Sb.coeff 0).map (Rat.castHom ℝ)).eval x) (((Sb.coeff 1).map (Rat.castHom ℝ)).eval x)
      (((Sb.coeff 2).map (Rat.castHom ℝ)).eval x) 1 t=evalRat Sb x t) ∧
    ∀ ε : ℝ, 0<ε → ∃ α₀ > (0:ℝ), ∀ α : ℚ, 0<α → (α:ℝ)<α₀ →
      ∃ T > (0:ℝ), ∀ θ : ℚ, 0<θ → (θ:ℝ)<T →
      Nonempty (PhysicalSpeed ⟨m,d,α,θ⟩ A.r.toNat (m+1) r (fun i => Sb.coeff i) ε) := by
  intro A n s d read
  have coeff := (actual_speed_coefficients (n := n) (admissible_tail_positive ok) η hg τ M Sb read).2
  constructor
  · intro x t
    rw [coeff,read,pencilAt_eq_linear,eval_sub,eval_mul,eval_C]
    simp [s,A]
  intro ε hp
  have dom := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have hm : 2 ≤ m := dom.1
  have ev : m%2=0 := dom.2.1
  have room : r.nu*(m:ℤ)≤A.r := dom.2.2.1
  have mr : (m:ℤ)≤A.r := by cases r <;> dsimp [Region.nu] at room <;> omega
  have deg : A.r=2*((D:ℤ)/2)-3*(m:ℤ)-2 := rfl
  have even : Even A.r.toNat := Nat.even_iff.mpr (by omega)
  have fits : r.nu.toNat*m≤A.r.toNat := by cases r <;> norm_num [Region.nu] at room ⊢ <;> omega
  exact physical_speed hm (by omega) even r fits d _ (admissible_graph_speed ok η hg τ M Sb read)
    (fun x u v => (coeff x u v) ▸ Complex.normSq_nonneg _) hp

/-- Restrictions on the closed lens are expressed with its actual deformed
bottom. In the plane class this predicate accepts every spatial point. -/
def speedRegion (r : Region) (p : Parameters) (x y : ℝ) : Prop :=
  r=.closedLens → x∈Icc (-1:ℝ) 1 ∧ bottomGraph p.m p.d p.α p.θ x≤y ∧ y≤0

def boundaryRead (p : Parameters) (a b S : Family) (t : ℝ) :=
  graphIntegral (bottomGraph p.m p.d p.α p.θ) a b S t-edgeIntegral (a.map onChord) (S.map onChord) t

/-- Strong comparison and distinct simple zeros on the original brackets,
for the actual integral from a single field. -/
def BoundaryCrossings {ι : Type*} {J : ℝ→ℝ} {v : ι→ℝ} (B : SignedBrackets J 0 (1/2) v) (f : ℝ→ℝ) : Prop :=
  (∃ e < B.margin/2, ∀ t ∈ bracketInputs B,
    DifferentiableAt ℝ f t ∧ max |f t-J t| |deriv f t-deriv J t|≤e) ∧
    ∃ q : ι→ℝ, Function.Injective q ∧ ∀ i, q i∈Ioo (B.left i) (B.right i) ∧ f (q i)=0 ∧ deriv f (q i)≠0

private theorem crossings_of_margin {ι : Type*} {J : ℝ→ℝ} {v : ι→ℝ} (B : SignedBrackets J 0 (1/2) v)
    {f : ℝ→ℝ} (err : ∃ e < B.margin/2, ∀ t ∈ bracketInputs B,
      DifferentiableAt ℝ f t ∧ max |f t-J t| |deriv f t-deriv J t|≤e) : BoundaryCrossings B f := by
  refine ⟨err,?_⟩
  obtain ⟨e,small,h⟩ := err
  have mem (i : ι) {x : ℝ} (hx : x∈Icc (B.left i) (B.right i)) : x∈bracketInputs B := mem_iUnion.mpr ⟨i,hx⟩
  let B' := B.perturb (g := f) (fun i x hx => ((le_max_left ..).trans (h x (mem i hx)).2).trans_lt small)
    (fun i x hx => ((le_max_right ..).trans (h x (mem i hx)).2).trans_lt small)
  exact B'.simple_zeros fun i x hx => (h x (mem i hx)).1.continuousAt.continuousWithinAt

def RealizedEdges {ι : Type*} {J : ℝ→ℝ} {v : ι→ℝ} {B : SignedBrackets J 0 (1/2) v}
    {b₀ : ℕ} {δ : ℝ} {Vb Sb : ℚ[X][X]} {Q : ℝ[X]} (chord : MatchedChord B b₀ δ Vb Sb Q)
    (D m : ℕ) (r : Region) (rule : Allocation.Rule) : Prop :=
  let A := Allocation.parameters D m r rule
  let d := ((m:ℤ)+1-r.nu).toNat
  ∃ α₀ > (0:ℝ), ∀ α : ℚ, 0<α → (α:ℝ)<α₀ → ∃ T > (0:ℝ), ∀ θ : ℚ, 0<θ → (θ:ℝ)<T →
    let p := Parameters.mk m d α θ
    ∃ a b : Family, ∃ U : Fin 3 → Plane,
      (∀ i : Fin (rule.order+2), (a.coeff i).totalDegree≤Allocation.spatialBudget D m r i ∧
        (b.coeff i).totalDegree≤Allocation.spatialBudget D m r i) ∧
      (∀ k ≥ rule.order+2, a.coeff k=0 ∧ b.coeff k=0) ∧
      (∀ i, (U i).totalDegree≤A.r.toNat+(2-i.val)*(m+1)) ∧
      (∃ ρ : ℚ, 0<ρ ∧ ∃ (N : ℕ) (V : Fin 3 → Plane),
        U=extendedBlock p A.r.toNat (m+1) r.nu.toNat ρ N V ∧
        ∀ i, (V i).totalDegree≤A.r.toNat+(2-i.val)*(m+1)-1) ∧
      ∀ᶠ k : ℕ in atTop, 0<k ∧
        let ν := r.nu.toNat
        let a' := extend k ν p.Δ a (C chord.profile)
        let S := extend k ν p.Δ (quadraticFamily U) (ChordKernel.chordSpeed chord.ξ chord.ℓ)
        (∀ x y t : ℝ, speedRegion r p x y → 0<atInput x y t S) ∧
        graphIntegral (bottomGraph m d α θ) a' b S=graphIntegral (bottomGraph m d α θ) a b (quadraticFamily U) ∧
        BoundaryCrossings B (boundaryRead p a' b S)

private theorem realize_matched_edges {ι : Type*} [Finite ι] {J : ℝ→ℝ} {v : ι→ℝ} {B : SignedBrackets J 0 (1/2) v}
    {D m : ℕ} {r : Region} {rule : Allocation.Rule} (ok : Allocation.admissible D m r rule=true)
    {order : ℕ} {δ : ℝ} {Vb Sb : ℚ[X][X]} {Q : ℝ[X]} (chord : MatchedChord B order δ Vb Sb Q)
    (spos : positiveOnEdge Sb (bracketInputs B)) (lifts : ∀ ε : ℝ, 0<ε → NumeratorLift D m r rule Vb ε)
    (eqn : ∀ x t : ℝ, form (((Sb.coeff 0).map (Rat.castHom ℝ)).eval x) (((Sb.coeff 1).map (Rat.castHom ℝ)).eval x)
      (((Sb.coeff 2).map (Rat.castHom ℝ)).eval x) 1 t=evalRat Sb x t)
    (speeds : ∀ ε : ℝ, 0<ε → ∃ α₀ > (0:ℝ), ∀ α : ℚ, 0<α → (α:ℝ)<α₀ →
      ∃ T > (0:ℝ), ∀ θ : ℚ, 0<θ → (θ:ℝ)<T → Nonempty (PhysicalSpeed
        ⟨m,((m:ℤ)+1-r.nu).toNat,α,θ⟩ (Allocation.parameters D m r rule).r.toNat (m+1) r (fun i => Sb.coeff i) ε)) :
    RealizedEdges chord D m r rule := by
  unfold RealizedEdges
  intro A d
  have hm : 2 ≤ m := (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
  have νp : 0<r.nu.toNat := by cases r <;> decide
  obtain ⟨ε,ep,integrals⟩ := bottom_quotient_tolerance B Vb Sb spos
  obtain ⟨a₀,ap,num⟩ := lifts ε ep
  obtain ⟨s₀,sp,speed⟩ := speeds ε ep
  refine ⟨min 1 (min a₀ s₀),lt_min zero_lt_one (lt_min ap sp),?_⟩
  intro α ha small
  have cap : α<1 := by exact_mod_cast small.trans_le (min_le_left ..)
  obtain ⟨u,up,getN⟩ := num α ha (lt_min_iff.mp (lt_min_iff.mp small).2).1
  obtain ⟨w,wp,getS⟩ := speed α ha (lt_min_iff.mp (lt_min_iff.mp small).2).2
  obtain ⟨g,gp,geo⟩ := graph_geometry hm d ha cap
  obtain ⟨b₀,bp,blend⟩ := same_field_boundary_on_graph chord hm d ha cap r.nu.toNat νp
  refine ⟨min (min u w) (min g b₀),lt_min (lt_min up wp) (lt_min gp bp),?_⟩
  intro θ ht close p
  obtain ⟨low,high⟩ := lt_min_iff.mp close
  obtain ⟨a,b,costs,trunc,nerror⟩ := getN θ ht (lt_min_iff.mp low).1
  obtain ⟨G⟩ := getS θ ht (lt_min_iff.mp low).2
  let c := bottomGraph m d α θ
  let S := quadraticFamily G.blocks
  have geom := geo θ ht (lt_min_iff.mp high).1
  have neg (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : c x≤0 := by
    rcases hx.1.eq_or_lt with e|l
    · rw [← e]; exact geom.2.1.le
    rcases hx.2.eq_or_lt with e|u
    · rw [e]; exact geom.2.2.1.le
    exact (geom.2.2.2.2.1 x ⟨l,u⟩).le
  have bottom := integrals p a b S (fun x hx => (geom.1 x hx).1)
    (fun x hx t => G.positive x (c x) t (fun _ => ⟨hx,le_refl _,neg x hx⟩))
    (fun x hx t h => (nerror x hx t h).2) (fun x hx t h => by
      simpa only [show ((0:Fin 3):ℕ)=0 by decide,show ((1:Fin 3):ℕ)=1 by decide,
        show ((2:Fin 3):ℕ)=2 by decide,eqn] using (G.close x hx t h).2)
  refine ⟨a,b,G.blocks,costs,trunc,G.cost,G.source,?_⟩
  filter_upwards [blend θ ht (lt_min_iff.mp high).2 a b S (fun x hx t _ => G.chord x hx t) bottom]
    with k hk
  obtain ⟨kp,pos,exactBottom,err⟩ := hk
  refine ⟨kp,fun x y t h => pos x y t (G.positive x y t h) ?_,exactBottom,crossings_of_margin B err⟩
  cases r with
  | plane => left; decide
  | closedLens =>
    right
    obtain ⟨hx,lo,_⟩ := h rfl
    exact closed_gap hm ha ht x y (c x) lo (geom.1 x hx).2.2.1.le (geom.1 x hx).2.2.2.2.1

/-- A single admissible row with its rational pencil, cutoff, signed
brackets and a physical field reading both edges on all those brackets. -/
def BoundaryOnRow (D m : ℕ) (r : Region) (rule : Allocation.Rule) (δ : ℝ) : Prop :=
  let A := Allocation.parameters D m r rule
  ∃ (η γ τ K : ℚ) (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]),
    let Rr := R.map (Rat.castHom ℝ)
    let Gc := G.map CoefficientFields.gaussianRationals.subtype
    let n := A.n.toNat
    let s := A.s.toNat
    let L := rule.order
    let J := fun t => imaginaryPeriod n s L η γ τ K t c (ResidueWeights.lift Rr) Gc
    ∃ v : Fin (Allocation.rowCount A rule).toNat → ℝ, Function.Injective v ∧
      (∀ i, v i∈Ioo 0 (1/2:ℝ) ∧ J (v i)=0 ∧ deriv J (v i)≠0) ∧
      ∃ B : SignedBrackets J 0 (1/2) v, ∃ M : ℕ, 0<M ∧ ∃ (Vb Sb : ℚ[X][X]) (Q : ℝ[X]),
        (∀ x t : ℝ, evalRat Vb x t=M*readPoint (M*x) t (bottomNumerator n s L η γ τ c Rr Gc)) ∧
        (∀ x t : ℝ, evalRat Sb x t=Complex.normSq ((pencilAt n s η γ τ t).eval ((M*x:ℝ):ℂ))) ∧
        ∃ chord : MatchedChord B A.b.toNat δ Vb Sb Q, RealizedEdges chord D m r rule

theorem admissible_same_field_crossings {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule=true) {δ : ℝ} (hp : 0<δ) : BoundaryOnRow D m r rule δ := by
  obtain ⟨η,γ,τ,K,R,c,G,matched⟩ := admissible_bottom_numerator ok hp
  obtain ⟨_,hg,_,_,v,inj,zeros,B,M,pos,Vb,Sb,Q,vread,sread,spos,⟨chord⟩,_,lift⟩ := matched
  obtain ⟨eqn,speed⟩ := admissible_physical_speed ok η (by exact_mod_cast hg : 0<(γ:ℝ)) τ M Sb sread
  exact ⟨η,γ,τ,K,R,c,G,v,inj,zeros,B,M,pos,Vb,Sb,Q,vread,sread,chord,
    realize_matched_edges ok chord spos lift eqn speed⟩

theorem guarantee_same_field_crossings (D : ℕ) (hD : 12≤D) (r : Region) {δ : ℝ} (hp : 0<δ) :
    ∃ m rule, Allocation.admissible D m r rule=true ∧
      Allocation.rowCount (Allocation.parameters D m r rule) rule=(Allocation.guarantee D r:ℤ) ∧ BoundaryOnRow D m r rule δ := by
  obtain ⟨m,rule,ok,count⟩ := (Allocation.guarantee_isGreatest D hD r).1
  exact ⟨m,rule,ok,count,admissible_same_field_crossings ok hp⟩

end Waterdrop.Pencil
