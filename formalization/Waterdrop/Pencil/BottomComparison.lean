module

public import Waterdrop.Analysis.RationalEdge
public import Waterdrop.Pencil.AxisNeighborhood
public import Waterdrop.Pencil.CountedBottom

/-! Comparison of the rational bottom edge and the original period in the
ordinary input coordinate, for the same brackets, rational data and cutoff. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Set Complex Filter MeasureTheory PlanarDynamics ResidueWeights RealAxis
open scoped Polynomial Topology

/-- The exact error on a regular open window is the negative imaginary part
of the two omitted tails, for every finite cutoff and every valid edge readout. -/
theorem bottom_error_eq_tails {n s L b : ℕ} {η γ τ K c : ℝ} (hb : L+1≤b)
    (R : ℝ[X]) (G : ℂ[X]) (inv : lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*G-1)
    (stable : ∀ x : ℝ, (fixedPoly n s η γ τ).eval (x:ℂ)≠0) (M : ℕ)
    {Vb Sb : ℚ[X][X]} (hV : ∀ x t : ℝ, evalRat Vb x t =
      M*readPoint (M*x) t (bottomNumerator n s L η γ τ c R G))
    (hS : ∀ x t : ℝ, evalRat Sb x t = normSq ((pencilAt n s η γ τ t).eval ((M*x:ℝ):ℂ)))
    {Cₘ : ℝ[X]} (read : ∀ t : ℝ, Cₘ.eval t =
      (∫ x in -(M:ℝ)..(M:ℝ), axisReference n s L b η γ τ c (lift R) G t x).im)
    (t : ℝ) (away : ∀ x : ℝ, (pencilAt n s η γ τ t).eval (x:ℂ)≠0)
    (hi : Integrable (fun x : ℝ => axisRemainder n s L b η γ τ c (lift R) t x))
    (whole : (∫ x : ℝ, axisRemainder n s L b η γ τ c (lift R) t x) =
      contourIntegral K (periodForm n s L η γ τ t c (lift R) G)) :
    edgeIntegral Vb Sb t - Cₘ.eval t - imaginaryPeriod n s L η γ τ K t c (lift R) G =
      -(QuadraticTails.twoTails (axisRemainder n s L b η γ τ c (lift R)) M t).im := by
  let F := axisRemainder n s L b η γ τ c (lift R)
  have finite := finite_bottom_comparison hb R G inv stable M hV hS read t away
  change edgeIntegral Vb Sb t-Cₘ.eval t = ∫ x in -(M:ℝ)..(M:ℝ), (F t (x:ℂ)).im at finite
  have imint : (∫ x in -(M:ℝ)..(M:ℝ), (F t (x:ℂ)).im) = (∫ x in -(M:ℝ)..(M:ℝ), F t (x:ℂ)).im :=
    intervalIntegral.intervalIntegral_im hi.intervalIntegrable
  have split := congrArg im ((QuadraticTails.interval_add_twoTails F M t hi).trans whole)
  change _ - (contourIntegral K (periodForm n s L η γ τ t c (lift R) G)).im = _
  rw [finite,imint,← split,add_im]
  ring

/-- Transfer of a complex tail estimate through an identity on a neighborhood.
The two derivatives are ordinary real input derivatives, also at endpoints of T. -/
theorem comparison_of_tail_germ {O T : Set ℝ} (ho : IsOpen O) (sub : T ⊆ O)
    {g J : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g O) (hJ : ContDiffOn ℝ 1 J O)
    {F : ℝ → ℂ → ℂ} {M : ℕ} {ε : ℝ}
    (eqn : ∀ t ∈ O, g t-J t = -(QuadraticTails.twoTails F M t).im)
    (small : QuadraticTails.smallOn F M T ε) (t : ℝ) (ht : t ∈ T) :
    max |g t-J t| |deriv g t-deriv J t| < ε := by
  have here := sub ht
  have dg := (hg.contDiffAt (ho.mem_nhds here)).differentiableAt (by simp)
  have dj := (hJ.contDiffAt (ho.mem_nhds here)).differentiableAt (by simp)
  obtain ⟨dt,value,slope⟩ := small t ht
  let tail := QuadraticTails.twoTails F M
  have dim : HasDerivAt (fun x => (tail x).im) (deriv tail t).im t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t dt.hasDerivAt
  have germ : (fun x => g x-J x) =ᶠ[𝓝 t] fun x => -(tail x).im :=
    (ho.eventually_mem here).mono (fun x hx => eqn x hx)
  have ds := germ.deriv_eq.trans dim.neg.deriv
  rw [deriv_fun_sub dg dj] at ds
  rw [eqn t here,ds,abs_neg,abs_neg,max_lt_iff]
  exact ⟨(abs_im_le_norm _).trans_lt value,(abs_im_le_norm _).trans_lt slope⟩

/-- Appendix C up to the chord approximation. One true uniform bound below
μ/8 applies to the entire union T. Both parameterized integrals are C¹ on
an explicitly open neighborhood, and the tail identity holds there exactly. -/
theorem admissible_bottom_period_comparison {D m : ℕ} {r : Region} {rule : Allocation.Rule}
    (ok : Allocation.admissible D m r rule = true) :
    let A := Allocation.parameters D m r rule
    let n := A.n.toNat
    let s := A.s.toNat
    let L := rule.order
    let b := A.b.toNat
    let Q := numeratorDegree n L A.qStar.toNat
    let N := (Allocation.rowCount A rule).toNat
    ∃ (η γ τ K : ℚ) (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]),
      0<η ∧ 0<γ ∧ 0<K ∧ (τ:ℝ) ∈ Ioo 0 1 ∧ R.Monic ∧ R.natDegree=Q ∧
      (A.correction=0 → R=X^Q ∧ c=0) ∧
      (∀ i<n, (R.map (Rat.castHom ℝ)).eval (fixedNode n τ i)≠0) ∧
      let Rr := R.map (Rat.castHom ℝ)
      let Rc := lift Rr
      let Gc := G.map CoefficientFields.gaussianRationals.subtype
      let V := lastCoefficient n s L η γ τ Rr Gc c
      let J := fun t => imaginaryPeriod n s L η γ τ K t c Rc Gc
      let F := axisRemainder n s L b η γ τ c Rc
      lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*Gc-1 ∧
      V≠0 ∧ V.natDegree+1+A.k.toNat+A.correction.toNat=2*n ∧ (V.natDegree:ℤ)+1≤A.last ∧
      ∃ U > (0:ℝ), WindowRoots n s η γ τ (U+1) K ∧
      ∃ p : Fin N → ℝ, Function.Injective p ∧
        (∀ i, p i ∈ Ioo 0 (1/2:ℝ) ∧ J (p i)=0 ∧ deriv J (p i)≠0) ∧
      ∃ B : SignedBrackets J 0 (1/2) p,
        let O := openWindowInputs n η (U+1)
        let T := bracketInputs B
        IsOpen O ∧ T ⊆ O ∧ ContDiffOn ℝ 1 J O ∧
        (∀ t ∈ O, (∀ x : ℝ, (pencilAt n s η γ τ t).eval (x:ℂ)≠0) ∧
          Integrable (fun x : ℝ => F t x) ∧
          (∫ x : ℝ, F t x) = contourIntegral K (periodForm n s L η γ τ t c Rc Gc)) ∧
        ∃ M : ℕ, 0<M ∧ ∃ (Vb Sb : ℚ[X][X]) (Cₘ : ℝ[X]),
          (∀ x t : ℝ, evalRat Vb x t = M*readPoint (M*x) t (bottomNumerator n s L η γ τ c Rr Gc)) ∧
          (∀ x t : ℝ, evalRat Sb x t = normSq ((pencilAt n s η γ τ t).eval ((M*x:ℝ):ℂ))) ∧
          positiveOnEdge Sb T ∧
          (∀ i, (Vb.coeff i).degree = ((bottomNumerator n s L η γ τ c Rr Gc).coeff i).degree) ∧
          Cₘ.degree < (b : WithBot ℕ) ∧
          (∀ t : ℝ, Cₘ.eval t = (∫ x in -(M:ℝ)..(M:ℝ), axisReference n s L b η γ τ c Rc Gc t x).im) ∧
          let g := fun t => edgeIntegral Vb Sb t-Cₘ.eval t
          ContDiffOn ℝ 1 g O ∧ (∀ t ∈ O, g t-J t = -(QuadraticTails.twoTails F M t).im) ∧
          ∃ e < B.margin/8, ∀ t ∈ T, max |g t-J t| |deriv g t-deriv J t| ≤ e := by
  let A := Allocation.parameters D m r rule
  let n := A.n.toNat
  let s := A.s.toNat
  let L := rule.order
  let b := A.b.toNat
  obtain ⟨η,γ,τ,K,R,c,G,he,hg,hK,hτ,mon,degree,raw,nodes,inv,nz,deg,cap,U,hU,roots,
    p,inj,zeros,B,windows,_,_,_,edges⟩ := admissible_counted_bottom ok
  let Rr := R.map (Rat.castHom ℝ)
  let Rc := lift Rr
  let Gc := G.map CoefficientFields.gaussianRationals.subtype
  let J := fun t => imaginaryPeriod n s L η γ τ K t c Rc Gc
  let F := axisRemainder n s L b η γ τ c Rc
  let O := openWindowInputs n η (U+1)
  let T := bracketInputs B
  have ho : IsOpen O := isOpen_openWindowInputs n η (U+1)
  have ηpos : 0<(η:ℝ) := by exact_mod_cast he
  have γnz : (γ:ℝ)≠0 := by exact_mod_cast hg.ne'
  have tests := of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  have order : (L:ℤ)+1 ≤ A.b := tests.2.2.2.2.2.2.2.1
  have hb : L+1 ≤ b := by dsimp [b]; omega
  have dc : Rc.natDegree = numeratorDegree n L A.qStar.toNat := by
    dsimp only [Rc,Rr,ResidueWeights.lift]
    rw [natDegree_map_eq_of_injective ofRealHom.injective,natDegree_map_eq_of_injective (Rat.castHom ℝ).injective]
    exact degree
  have rc : Rc≠0 := ((mon.map _).map _).ne_zero
  have sub (t : ℝ) (ht : t ∈ T) : t ∈ O := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    have inside : t ∈ Ioo 0 (1/2:ℝ) := ⟨(B.endpoints i).1.trans_le hi.1,hi.2.trans_lt (B.endpoints i).2.2.2⟩
    obtain ⟨j,hj,u,hu,same⟩ := windows t ht
    exact (mem_openWindowInputs ηpos).mpr ⟨inside,j,hj,u,by linarith,same⟩
  obtain ⟨smooth,axis⟩ := roots.axis_on_open_windows hK hτ (admissible_orders ok).1 (admissible_tail_positive ok)
    ηpos γnz hb (admissible_tail_budget ok) Rc Gc c rc dc inv
  obtain ⟨M,hM,tail⟩ := axisRemainder_cutoff (admissible_orders ok).1 (admissible_tail_positive ok)
    hb (admissible_tail_budget ok) η γnz τ c Rc rc dc (div_pos B.positive (by norm_num : (0:ℝ)<16))
  obtain ⟨Vb,Sb,Cₘ,hV,hS,hspeed,exactDeg,cDeg,read,_⟩ := edges M
  have nonzero (t : ℝ) (ht : t ∈ O) (x : ℝ) : evalRat Sb x t ≠ 0 := by
    rw [hS]
    exact (normSq_pos.mpr ((axis _ ht).1 _)).ne'
  have polynomial : ContDiff ℝ 1 Cₘ.eval := by simpa only [coe_aeval_eq_eval] using! Cₘ.contDiff_aeval (𝕜 := ℝ) 1
  have dg := (edgeIntegral_contDiffOn Vb Sb 1 ho (fun t ht x _ => nonzero t ht x)).sub polynomial.contDiffOn
  have eqn (t : ℝ) (ht : t ∈ O) : edgeIntegral Vb Sb t-Cₘ.eval t-J t = -(QuadraticTails.twoTails F M t).im :=
    bottom_error_eq_tails hb Rr Gc inv (fun x hit => (lt_irrefl (0:ℝ)) (roots.fixed_below x hit)) M hV hS
      read t (axis t ht).1 (axis t ht).2.1 (axis t ht).2.2
  have small : QuadraticTails.smallOn F M T (B.margin/16) := by
    intro t ht
    have inside := ((mem_openWindowInputs ηpos).mp (sub t ht)).1
    exact tail t ⟨by linarith [inside.1],by linarith [inside.2]⟩
  exact ⟨η,γ,τ,K,R,c,G,he,hg,hK,hτ,mon,degree,raw,nodes,inv,nz,deg,cap,U,hU,roots,p,inj,zeros,B,
    ho,sub,smooth,axis,M,hM,Vb,Sb,Cₘ,hV,hS,hspeed,exactDeg hM,cDeg,read,dg,eqn,B.margin/16,
    by linarith [B.positive],fun t ht => (comparison_of_tail_germ ho sub dg smooth eqn small t ht).le⟩

/-- For either positivity region the maximizing row attains the whole-axis and
bottom-edge comparison on brackets indexed by the theorem's exact guarantee. -/
theorem guarantee_bottom_period_comparison (D : ℕ) (hD : 12≤D) (r : Region) :
    ∃ m rule, Allocation.admissible D m r rule = true ∧
      let A := Allocation.parameters D m r rule
      let n := A.n.toNat
      let s := A.s.toNat
      let L := rule.order
      let b := A.b.toNat
      Allocation.rowCount A rule = (Allocation.guarantee D r:ℤ) ∧
      ∃ (η γ τ K : ℚ) (R : ℚ[X]) (c : ℚ) (G : CoefficientFields.gaussianRationals[X]),
        R.Monic ∧ R.natDegree = numeratorDegree n L A.qStar.toNat ∧
        let Rr := R.map (Rat.castHom ℝ)
        let Gc := G.map CoefficientFields.gaussianRationals.subtype
        let J := fun t => imaginaryPeriod n s L η γ τ K t c (lift Rr) Gc
        ∃ p : Fin (Allocation.guarantee D r) → ℝ, Function.Injective p ∧
          (∀ i, J (p i)=0 ∧ deriv J (p i)≠0) ∧
        ∃ B : SignedBrackets J 0 (1/2) p, ∃ O : Set ℝ, IsOpen O ∧ bracketInputs B ⊆ O ∧
          ContDiffOn ℝ 1 J O ∧
          (∀ t ∈ O, Integrable (fun x : ℝ => axisRemainder n s L b η γ τ c (lift Rr) t x) ∧
            (∫ x : ℝ, axisRemainder n s L b η γ τ c (lift Rr) t x).im = J t) ∧
          ∃ M : ℕ, 0<M ∧ ∃ (Vb Sb : ℚ[X][X]) (Cₘ : ℝ[X]),
            (∀ x t : ℝ, evalRat Vb x t = M*readPoint (M*x) t (bottomNumerator n s L η γ τ c Rr Gc)) ∧
            (∀ x t : ℝ, evalRat Sb x t = normSq ((pencilAt n s η γ τ t).eval ((M*x:ℝ):ℂ))) ∧
            positiveOnEdge Sb (bracketInputs B) ∧ Cₘ.degree < (b : WithBot ℕ) ∧
            (∀ t : ℝ, Cₘ.eval t = (∫ x in -(M:ℝ)..(M:ℝ), axisReference n s L b η γ τ c (lift Rr) Gc t x).im) ∧
            let g := fun t => edgeIntegral Vb Sb t-Cₘ.eval t
            ContDiffOn ℝ 1 g O ∧ ∃ e < B.margin/8, ∀ t ∈ bracketInputs B,
              max |g t-J t| |deriv g t-deriv J t| ≤ e := by
  obtain ⟨m,rule,ok,row⟩ := (Allocation.guarantee_isGreatest D hD r).1
  obtain ⟨η,γ,τ,K,R,c,G,_,_,_,_,mon,degree,_,_,_,_,_,_,U,_,_,p,inj,zeros,B,
    ho,sub,smooth,axis,M,hM,Vb,Sb,Cₘ,hV,hS,speed,_,degC,read,dg,_,err⟩ :=
    admissible_bottom_period_comparison ok
  refine ⟨m,rule,ok,row,η,γ,τ,K,R,c,G,mon,degree,?_⟩
  have count := congrArg Int.toNat row
  simp only [Int.toNat_natCast] at count
  rw [← count]
  exact ⟨p,inj,fun i => (zeros i).2,B,_,ho,sub,smooth,
    fun t ht => ⟨(axis t ht).2.1,congrArg im (axis t ht).2.2⟩,
    M,hM,Vb,Sb,Cₘ,hV,hS,speed,degC,read,dg,err⟩

end Waterdrop.Pencil
