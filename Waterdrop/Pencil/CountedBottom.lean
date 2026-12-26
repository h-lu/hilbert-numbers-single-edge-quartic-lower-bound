module

public import Waterdrop.Pencil.PeriodCrossings
public import Waterdrop.Pencil.RowCount
public import Waterdrop.Pencil.AxisDecay
public import Waterdrop.Analysis.LocalBrackets
public import Waterdrop.Allocation.Feasible

/-! Equation (4.3) counts disjoint brackets of the original contour period.
The same rational pencil supplies the reference and the positive denominator
of the rescaled real-axis edge on the entire closed bracket set T. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Lagrange Set Complex PlanarDynamics ResidueWeights
open scoped Polynomial

def bracketInputs {ι : Type*} {P : ℝ → ℝ} {a b : ℝ} {p : ι → ℝ} (B : SignedBrackets P a b p) : Set ℝ :=
  ⋃ i, Icc (B.left i) (B.right i)

theorem bracketInputs_compact {ι : Type*} [Finite ι] {P : ℝ → ℝ} {a b : ℝ} {p : ι → ℝ}
    (B : SignedBrackets P a b p) : IsCompact (bracketInputs B) := isCompact_iUnion fun _ => isCompact_Icc

/-- Both infinite tails use the same integer cutoff and one eighth of
the signed endpoint and derivative margin of the selected brackets. -/
def bracketCutoff {ι : Type*} {P : ℝ → ℝ} {a b : ℝ} {p : ι → ℝ}
    (B : SignedBrackets P a b p) (F : ℝ → ℂ → ℂ) : Prop :=
  ∃ M : ℕ, 0<M ∧ QuadraticTails.smallOn F M (bracketInputs B) (B.margin/8)

/-- The analytic period has at least the full row count in (4.3). Its signed
brackets, rational pencil and numerator are chosen before the cutoff M. -/
theorem admissible_counted_bottom {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let s := A.s.toNat
    let L := rule.order
    let Q := numeratorDegree n L A.qStar.toNat
    let N := (Allocation.rowCount A rule).toNat
    ∃ (η γ τ K : ℚ) (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]),
      0<η ∧ 0<γ ∧ 0<K ∧ (τ:ℝ) ∈ Ioo 0 1 ∧ R.Monic ∧ R.natDegree=Q ∧
      (A.correction=0 → R=X^Q ∧ c=0) ∧
      (∀ i<n, (R.map (Rat.castHom ℝ)).eval (fixedNode n τ i) ≠ 0) ∧
      let Rr := R.map (Rat.castHom ℝ)
      let Gc := G.map CoefficientFields.gaussianRationals.subtype
      let V := lastCoefficient n s L η γ τ Rr Gc c
      let J := fun t => imaginaryPeriod n s L η γ τ K t c (lift Rr) Gc
      let ref := axisReference n s L A.b.toNat η γ τ c (lift Rr) Gc
      lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*Gc-1 ∧
      V≠0 ∧ V.natDegree+1+A.k.toNat+A.correction.toNat=2*n ∧ (V.natDegree:ℤ)+1≤A.last ∧
      ∃ U > (0:ℝ), WindowRoots n s η γ τ (U+1) K ∧
      ∃ p : Fin N → ℝ, Function.Injective p ∧
        (∀ i, p i ∈ Ioo 0 (1/2:ℝ) ∧ J (p i)=0 ∧ deriv J (p i)≠0) ∧
      ∃ B : SignedBrackets J 0 (1/2) p,
        (∀ t ∈ bracketInputs B, ∃ j≤n, ∃ u : ℝ, |u|<U ∧ t=windowInput n j η u) ∧
        (∀ t ∈ bracketInputs B, ∀ x : ℝ, (pencilAt n s η γ τ t).eval (x:ℂ) ≠ 0) ∧
        (∀ t w : ℂ, 0≤w.im → AnalyticAt ℂ (ref t) w) ∧
        bracketCutoff B (axisRemainder n s L A.b.toNat η γ τ c (lift Rr)) ∧
        ∀ M : ℕ, ∃ (Vb Sb : ℚ[X][X]) (Cₘ : ℝ[X]),
          (∀ x t : ℝ, RealAxis.evalRat Vb x t = M * RealAxis.readPoint (M*x) t (bottomNumerator n s L η γ τ c Rr Gc)) ∧
          (∀ x t : ℝ, RealAxis.evalRat Sb x t = normSq ((pencilAt n s η γ τ t).eval ((M*x:ℝ):ℂ))) ∧
          RealAxis.positiveOnEdge Sb (bracketInputs B) ∧
          (0<M → ∀ i, (Vb.coeff i).degree = ((bottomNumerator n s L η γ τ c Rr Gc).coeff i).degree) ∧
          Cₘ.degree < (A.b.toNat : WithBot ℕ) ∧
          (∀ t : ℝ, Cₘ.eval t = (∫ x in -(M:ℝ)..(M:ℝ), ref t x).im) ∧
          ∀ t ∈ bracketInputs B, (∫ x in (-1:ℝ)..1, RealAxis.evalRat Vb x t / RealAxis.evalRat Sb x t) - Cₘ.eval t =
            ∫ w in -(M:ℝ)..(M:ℝ), (axisRemainder n s L A.b.toNat η γ τ c (lift Rr) t w).im := by
  classical
  let A := Allocation.parameters D m r rule
  let n := A.n.toNat
  let s := A.s.toNat
  let L := rule.order
  let k := A.k.toNat
  let Q := numeratorDegree n L A.qStar.toNat
  let N := (Allocation.rowCount A rule).toNat
  let idx := (j : Fin (n+1)) × Fin (windowOrder n L k (Q-k) j)
  have card : (Fintype.card idx : ℤ) = Allocation.rowCount A rule := admissible_crossing_card ok
  let e : Fin N ≃ idx := (Fintype.equivFinOfCardEq (by simpa only [Int.toNat_natCast] using congrArg Int.toNat card)).symm
  obtain ⟨η,γ,τ,K,R,c,G,he,hg,hK,hτ,mon,deg,raw,nodes,inv,nz,degree,cap,U,pos,roots,t,inj,zeros,⟨old⟩⟩ :=
    admissible_period_crossings ok
  let p := t ∘ e
  let j := fun i : Fin N => ((e i).1:ℕ)
  let l := fun i => windowInput n (j i) η (-U)
  let rgt := fun i => windowInput n (j i) η U
  have hη : (0:ℝ)<η := by exact_mod_cast he
  have width (i : Fin N) : 0 < (η:ℝ)*height n (j i) := mul_pos hη (height_pos ..)
  have up (i : Fin N) : StrictMono (windowInput n (j i) η) := fun _ _ lt => add_lt_add_right (mul_lt_mul_of_pos_left lt (width i)) _
  have inside (i : Fin N) : p i ∈ Ioo (l i) (rgt i) := by
    obtain ⟨u,hu,eqn⟩ := (zeros (e i)).2.2.2
    exact ⟨(up i (abs_lt.mp hu).1).trans_eq eqn.symm,eqn.trans_lt (up i (abs_lt.mp hu).2)⟩
  obtain ⟨B,contain⟩ := localize_brackets (reindexBrackets old e.toEmbedding) (fun i => (zeros (e i)).2.1) inside
  have windows (v : ℝ) (hv : v ∈ bracketInputs B) : ∃ h≤n, ∃ u : ℝ, |u|<U ∧ v=windowInput n h η u := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    obtain ⟨h₁,h₂⟩ := contain i hi
    let b := (η:ℝ)*height n (j i)
    let a := center n (j i)
    change a+b*(-U)<v at h₁
    change v<a+b*U at h₂
    have bp : 0<b := width i
    refine ⟨j i,Nat.le_of_lt_succ (e i).1.isLt,(v-a)/b,abs_lt.mpr ⟨(lt_div_iff₀ bp).mpr (by linarith),
      (div_lt_iff₀ bp).mpr (by linarith)⟩,?_⟩
    change v=a+b*((v-a)/b)
    field_simp
    ring
  have regular (v : ℝ) (hv : v ∈ bracketInputs B) (x : ℝ) : (pencilAt n s η γ τ v).eval (x:ℂ) ≠ 0 := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    have span : v ∈ Icc 0 (1/2:ℝ) := ⟨(B.endpoints i).1.le.trans hi.1,hi.2.trans (B.endpoints i).2.2.2.le⟩
    obtain ⟨h,bound,u,hu,rfl⟩ := windows v hv
    exact roots.nonreal_on_window bound (by linarith) span x
  have tests := of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  have fb : (L:ℤ)+1 ≤ A.b := tests.2.2.2.2.2.2.2.1
  have budget : L+1 ≤ A.b.toNat := by omega
  refine ⟨η,γ,τ,K,R,c,G,he,hg,hK,hτ,mon,deg,raw,nodes,inv,nz,degree,cap,U,pos,roots,p,inj.comp e.injective,
    fun i => ⟨(zeros (e i)).1,(zeros (e i)).2.1,(zeros (e i)).2.2.1⟩,B,windows,regular,?_,?_,?_⟩
  · exact fun t _ hw => roots.reference_analytic _ _ _ _ _ t hw
  · let Rc := lift (R.map (Rat.castHom ℝ))
    have mc : Rc.Monic := (mon.map _).map _
    have dc : Rc.natDegree=Q := by
      unfold Rc ResidueWeights.lift
      rw [natDegree_map_eq_of_injective ofRealHom.injective,
        natDegree_map_eq_of_injective (Rat.castHom ℝ).injective]
      exact deg
    obtain ⟨M,hM,tail⟩ := axisRemainder_cutoff (admissible_orders ok).1 (admissible_tail_positive ok) budget
      (admissible_tail_budget ok) (η:ℝ) (by exact_mod_cast hg.ne' : (γ:ℝ)≠0) (τ:ℝ) (c:ℝ) Rc mc.ne_zero dc
      (div_pos B.positive (by norm_num : (0:ℝ)<8))
    refine ⟨M,hM,fun v hv => tail v ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    exact ⟨by linarith [(B.endpoints i).1,hi.1],by linarith [(B.endpoints i).2.2.2,hi.2]⟩
  · intro M
    obtain ⟨Vb,Sb,hV,hS⟩ := rational_bottom_edge n s L η γ τ c R G M
    obtain ⟨Cₘ,degC,read⟩ := roots.reference_polynomial budget c (lift (R.map (Rat.castHom ℝ))) (G.map _) M
    refine ⟨Vb,Sb,Cₘ,hV,hS,bottom_speed_lower_bound M (bracketInputs_compact B) regular hS,
      fun hM => RealAxis.scaled_coefficient_degree (by exact_mod_cast hM.ne') hV,degC,read,?_⟩
    exact fun t ht => finite_bottom_comparison budget _ _ inv (fun x h => (lt_irrefl (0:ℝ)) (roots.fixed_below x h))
      M hV hS read t (regular t ht)

/-- For each D and positivity region the maximizing row gives Nᵥ(D)
distinct simple zeros of the original contour integral. -/
theorem guarantee_period_crossings (D : ℕ) (hD : 12≤D) (r : Region) :
    ∃ m rule, Allocation.admissible D m r rule = true ∧
      let A := Allocation.parameters D m r rule
      Allocation.rowCount A rule = (Allocation.guarantee D r:ℤ) ∧
      ∃ (η γ τ K : ℚ) (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]),
        R.Monic ∧ R.natDegree = numeratorDegree A.n.toNat rule.order A.qStar.toNat ∧
        let J := fun t => imaginaryPeriod A.n.toNat A.s.toNat rule.order η γ τ K t c
          (lift (R.map (Rat.castHom ℝ))) (G.map CoefficientFields.gaussianRationals.subtype)
        ∃ p : Fin (Allocation.guarantee D r) → ℝ, Function.Injective p ∧
          (∀ i, p i ∈ Ioo 0 (1/2:ℝ) ∧ J (p i)=0 ∧ deriv J (p i)≠0) ∧ Nonempty (SignedBrackets J 0 (1/2) p) := by
  obtain ⟨m,rule,ok,row⟩ := (Allocation.guarantee_isGreatest D hD r).1
  obtain ⟨η,γ,τ,K,R,c,G,_,_,_,_,mon,deg,_,_,_,_,_,_,_,_,_,p,inj,zeros,B,_⟩ := admissible_counted_bottom ok
  refine ⟨m,rule,ok,row,η,γ,τ,K,R,c,G,mon,deg,?_⟩
  have count := congrArg Int.toNat row
  simp only [Int.toNat_natCast] at count
  rw [← count]
  exact ⟨p,inj,zeros,⟨B⟩⟩

end Waterdrop.Pencil
