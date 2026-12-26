module

public import Waterdrop.Pencil.AxisPeriod

/-! Ordinary input neighborhoods of the sampled windows. All real-axis
identities on this open set are identities of germs, including at bracket endpoints. -/

@[expose] public noncomputable section
namespace Waterdrop.Pencil
open Polynomial Complex Set Filter MeasureTheory ResidueWeights
open scoped Polynomial Topology

def windowCoordinate (n j : ℕ) (η t : ℝ) : ℝ := (t-center n j)/(η*height n j)

def openWindowInputs (n : ℕ) (η U : ℝ) : Set ℝ :=
  Ioo 0 (1/2:ℝ) ∩ ⋃ j : Fin (n+1), (windowCoordinate n j η) ⁻¹' Ioo (-U) U

theorem isOpen_openWindowInputs (n : ℕ) (η U : ℝ) : IsOpen (openWindowInputs n η U) :=
  isOpen_Ioo.inter (isOpen_iUnion fun _ => isOpen_Ioo.preimage
    ((continuous_id.sub continuous_const).div_const _))

private theorem window_right_inverse (n j : ℕ) {η : ℝ} (pos : 0<η) (t : ℝ) :
    windowInput n j η (windowCoordinate n j η t) = t := by
  dsimp only [windowInput,windowCoordinate]
  field_simp [pos.ne',(height_pos n j).ne']
  ring

private theorem window_left_inverse (n j : ℕ) {η : ℝ} (pos : 0<η) (u : ℝ) :
    windowCoordinate n j η (windowInput n j η u) = u := by
  dsimp only [windowCoordinate,windowInput]
  field_simp [pos.ne',(height_pos n j).ne']
  ring

theorem mem_openWindowInputs {n : ℕ} {η U t : ℝ} (pos : 0<η) :
    t ∈ openWindowInputs n η U ↔ t ∈ Ioo 0 (1/2:ℝ) ∧
      ∃ j≤n, ∃ u : ℝ, |u|<U ∧ t=windowInput n j η u := by
  constructor
  · rintro ⟨ht,mem⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp mem
    exact ⟨ht,j,Nat.le_of_lt_succ j.isLt,windowCoordinate n j η t,abs_lt.mpr hj,
      (window_right_inverse n j pos t).symm⟩
  · rintro ⟨ht,j,hj,u,hu,rfl⟩
    refine ⟨ht,mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_of_le hj⟩,?_⟩⟩
    change windowCoordinate n j η (windowInput n j η u) ∈ Ioo (-U) U
    rw [window_left_inverse n j pos]
    exact abs_lt.mp hu

/-- For a single pencil, the actual complex period identity holds throughout
the open window union, and the imaginary period is C¹ in the physical input t. -/
theorem WindowRoots.axis_on_open_windows {n s L b qStar : ℕ} {η γ τ U : ℝ} {K : ℚ}
    (roots : WindowRoots n s η γ τ U K) (positive : 0<K) (scale : τ ∈ Ioo 0 1)
    (hn : 0<n) (hs : 0<s) (hη : 0<η) (hγ : γ≠0) (hb : L+1 ≤ b)
    (cap : qStar+2 ≤ n+(b+1)*s) (R G : ℂ[X]) (c : ℝ) (rn : R≠0)
    (degree : R.natDegree=numeratorDegree n L qStar)
    (inv : lift (fixedDivisor n L τ) ∣ fixedPoly n s η γ τ*G-1) :
    let O := openWindowInputs n η U
    let f := axisRemainder n s L b η γ τ c R
    let J := fun t => imaginaryPeriod n s L η γ τ K t c R G
    ContDiffOn ℝ 1 J O ∧ ∀ t ∈ O, (∀ x : ℝ, (pencilAt n s η γ τ t).eval (x:ℂ)≠0) ∧
      Integrable (fun x : ℝ => f t x) ∧
      (∫ x : ℝ, f t x) = contourIntegral K (periodForm n s L η γ τ t c R G) := by
  let J := fun t => imaginaryPeriod n s L η γ τ K t c R G
  obtain ⟨C,pos,large⟩ := axisRemainder_decay hn hs hb cap η hγ τ c R rn degree
  constructor
  · intro t ht
    obtain ⟨inside,j,hj,u,hu,eqn⟩ := (mem_openWindowInputs hη).mp ht
    let g := windowInput n j η
    let k := windowCoordinate n j η
    have gc : Continuous g := continuous_const.add (continuous_const.mul continuous_id)
    have atU : g u = t := eqn.symm
    have moved : ∀ᶠ v in 𝓝 u, g v ∈ Ioo 0 (1/2:ℝ) :=
      gc.continuousAt.eventually (isOpen_Ioo.mem_nhds (show g u ∈ Ioo 0 (1/2:ℝ) by rwa [atU]))
    have near := moved.mono (fun _ h => Ioo_subset_Icc_self h)
    have df : ContDiffAt ℝ 1 (J ∘ g) u := (roots.period_C1_germ positive scale hj hu near L R G c inv).1
    have same : k t=u := eqn ▸ window_left_inverse n j hη u
    have dc : ContDiff ℝ 1 k := (contDiff_id.sub contDiff_const).div_const _
    have back := (same ▸ df : ContDiffAt ℝ 1 (J ∘ g) (k t)).comp t dc.contDiffAt
    apply back.contDiffWithinAt.congr
    · exact fun x _ => congrArg J (window_right_inverse n j hη x).symm
    · exact congrArg J (window_right_inverse n j hη t).symm
  · intro t ht
    obtain ⟨inside,j,hj,u,hu,rfl⟩ := (mem_openWindowInputs hη).mp ht
    have ht' := Ioo_subset_Icc_self inside
    have absBound : |windowInput n j η u|≤1 := abs_le.mpr
      ⟨by linarith [inside.1],by linarith [inside.2]⟩
    exact ⟨roots.nonreal_on_window hj hu.le ht',roots.axis_integral_eq_contour positive scale hj hu.le ht'
      hb R G c inv ⟨C,pos,large.mono (fun _ h => (h _ absBound).2.1)⟩⟩

end Waterdrop.Pencil
