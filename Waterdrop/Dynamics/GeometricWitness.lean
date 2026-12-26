module

public import Waterdrop.Dynamics.BoundaryWitness
public import Waterdrop.Lens.CriticalNeighborhood

@[expose] public section

/-! Positive levels and boundary crossings for the same rational deformation,
in both speed regions at every degree in Theorem 1.1. -/

noncomputable section
namespace Waterdrop
open Set Hilbert16Target Lens Lens.ChordExtension PlaneCurvature ConvexLevels

theorem SpeedPositive.on_closure {A : Waterdrop.Family} {r : Region} {g : ℝ→ℝ} (h : SpeedPositive A r g) :
    ∀ z∈closure (lensSet g), 0<atPoint A.S z := by
  cases r with
  | plane => exact fun z _ => h z
  | closedLens => exact h

theorem Lens.EnergyGeometry.field_neighborhood {p : Lens.Parameters} {c : Space} (geo : EnergyGeometry p c)
    (A : Waterdrop.Family) (hA : A.H=p.H) (hs : ∀ z∈closure (lensSet (bottomGraph p.m p.d p.α p.θ)), 0<atPoint A.S z) :
    Saddle (A.field 0) leftVertex ∧ Saddle (A.field 0) rightVertex ∧
    ∃ K : Set Space, IsCompact K ∧ closure (lensSet (bottomGraph p.m p.d p.α p.θ)) ⊆ interior K ∧
      (∀ z∈K, 0<atPoint A.S z) ∧ equilibria (A.field 0) ∩ K={c,leftVertex,rightVertex} := by
  let Ω := lensSet (bottomGraph p.m p.d p.α p.θ)
  let V : Set Space := {c,leftVertex,rightVertex}
  have all {z : Space} (hz : z∈V) : z∈closure Ω ∧ Critical p.H z := by
    change z∈{c,leftVertex,rightVertex} at hz
    rw [← geo.closed_critical] at hz
    exact hz
  have l := all (z := leftVertex) (Or.inr (Or.inl rfl))
  have r := all (z := rightVertex) (Or.inr (Or.inr rfl))
  refine ⟨vertex_saddle p A hA _ rfl ((chord_critical_iff p _ rfl).1 l.2) geo.transverse_vertices.1
    (hs _ l.1).ne',vertex_saddle p A hA _ rfl ((chord_critical_iff p _ rfl).1 r.2)
    geo.transverse_vertices.2 (hs _ r.1).ne',?_⟩
  obtain ⟨K,_,inner,count⟩ := geo.critical_neighborhood
  have cs : Continuous (atPoint A.S) := ((AnalyticOnNhd.eval_mvPolynomial (toReal A.S)).contDiff (n := 1)).continuous
  obtain ⟨L,lc,lb,ls⟩ := exists_compact_between geo.compact_closure (isOpen_interior.inter
    (isOpen_lt (continuous_const (y := (0:ℝ))) cs)) (fun z hz => ⟨inner hz,hs z hz⟩)
  refine ⟨L,lc,lb,fun _ hz => (ls hz).2,?_⟩
  ext z
  constructor
  · rintro ⟨eq,hz⟩
    rw [← count]
    refine ⟨interior_subset (ls hz).1,?_⟩
    rw [← hA]
    exact (drift_zero_iff (ls hz).2.ne').1 eq
  · intro hz
    have info := all hz
    refine ⟨(drift_zero_iff (hs _ info.1).ne').2 (hA.symm ▸ info.2),interior_subset (lb info.1)⟩

theorem Lens.EnergyGeometry.oneNest {p : Lens.Parameters} {c : Space} (geo : EnergyGeometry p c)
    (A : Waterdrop.Family) (hA : A.H=p.H) {ι : Type*} (h : ι→ℝ) (inj : Function.Injective h)
    (loc : ∀ i, h i∈Ioo 0 (atPoint p.H c)) :
    PlanarDynamics.OneNest c (fun i => energyOval A (bottomGraph p.m p.d p.α p.θ) (h i)) := by
  unfold energyOval
  rw [hA]
  exact ConvexLevels.oneNest geo.center_mem (fun i => (loc i).2) inj (fun i => (geo.levels _ (loc i)).1)

/-- The center is the sole equilibrium in each bounded positive-level
interior. The two vertices lie off the level and outside that component. -/
theorem Lens.EnergyGeometry.level_equilibria {p : Lens.Parameters} {c : Space} (geo : EnergyGeometry p c)
    (A : Waterdrop.Family) (hA : A.H=p.H)
    (hs : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z) {h : ℝ}
    (hh : h∈Ioo 0 (atPoint p.H c)) :
    let O := energyOval A (bottomGraph p.m p.d p.α p.θ) h
    let U := connectedComponentIn Oᶜ c
    equilibria (A.field 0) ∩ U={c} ∧ leftVertex∉O ∧ rightVertex∉O ∧ leftVertex∉U ∧ rightVertex∉U := by
  intro O U
  let Ω := lensSet (bottomGraph p.m p.d p.α p.θ)
  have lev : O=level Ω (atPoint p.H) h := by dsimp [O,energyOval,level,Ω]; rw [hA]
  have reg : U=above Ω (atPoint p.H) h := by
    change connectedComponentIn Oᶜ c=_
    rw [lev,(geo.levels h hh).1.interior_eq]
  have vl : leftVertex∉Ω := fun hz => lt_irrefl 0 hz.2.2
  have vr : rightVertex∉Ω := fun hz => lt_irrefl 0 hz.2.2
  rw [reg,lev]
  refine ⟨?_,fun hz => vl hz.1,fun hz => vr hz.1,fun hz => vl hz.1,fun hz => vr hz.1⟩
  ext z
  constructor
  · rintro ⟨fixed,hz⟩
    have crit := (drift_zero_iff (hs _ hz.1).ne').1 fixed
    rw [hA] at crit
    have mem : z∈{w∈closure Ω | Critical p.H w} := ⟨subset_closure hz.1,crit⟩
    rw [geo.closed_critical] at mem
    rcases mem with eq|eq|eq
    · exact eq
    · exact (vl (eq ▸ hz.1)).elim
    · exact (vr (eq ▸ hz.1)).elim
  · rintro rfl
    exact ⟨(drift_zero_iff (hs _ geo.center_mem).ne').2 (hA.symm ▸ geo.center_critical),geo.center_mem,hh.2⟩

/-- The standard angular velocity of the actual unperturbed field about c. -/
def angularRate (A : Waterdrop.Family) (c z : Space) : ℝ :=
  ((z 0-c 0)*fieldValue (A.field 0) z 1-(z 1-c 1)*fieldValue (A.field 0) z 0) /
    ((z 0-c 0)^2+(z 1-c 1)^2)

theorem Lens.EnergyGeometry.angular_lower_bound {p : Lens.Parameters} {c : Space} (geo : EnergyGeometry p c)
    (A : Waterdrop.Family) (hA : A.H=p.H)
    (hs : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z) {h : ℝ}
    (hh : h∈Ioo 0 (atPoint p.H c)) :
    ∃ δ>0, ∀ z∈energyOval A (bottomGraph p.m p.d p.α p.θ) h, δ≤angularRate A c z := by
  let O := level (lensSet (bottomGraph p.m p.d p.α p.θ)) (atPoint p.H) h
  have eq : energyOval A (bottomGraph p.m p.d p.α p.θ) h=O := by unfold energyOval; rw [hA]; rfl
  have disk := (geo.levels h hh).1
  have ne {z : Space} (hz : z∈O) : z≠c := fun ez => hh.2.ne (hz.2.symm.trans (congrArg (atPoint p.H) ez))
  have sq {z : Space} (hz : z∈O) : 0<(z 0-c 0)^2+(z 1-c 1)^2 := by
    by_contra! le
    apply ne hz
    have sum := (add_nonneg (sq_nonneg (z 0-c 0)) (sq_nonneg (z 1-c 1))).antisymm' le
    obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (z 0-c 0)) (sq_nonneg (z 1-c 1))).mp sum
    funext i
    fin_cases i
    · exact sub_eq_zero.mp ((sq_eq_zero_iff).mp a)
    · exact sub_eq_zero.mp ((sq_eq_zero_iff).mp b)
  have numerator (z : Space) :
      (z 0-c 0)*fieldValue (A.field 0) z 1-(z 1-c 1)*fieldValue (A.field 0) z 0 =
      atPoint A.S z*(atPoint (MvPolynomial.pderiv 0 p.H) z*(c 0-z 0)+atPoint (MvPolynomial.pderiv 1 p.H) z*(c 1-z 1)) := by
    simp [fieldValue,Family.field,Family.drift,hA,atPoint,toReal]
    ring
  have cont : ContinuousOn (angularRate A c) O := by
    have fieldcont := (Hilbert16.polynomialJacobian (A.field 0)).1.continuous
    have cx := (continuous_apply (0:Fin 2)).comp fieldcont
    have cy := (continuous_apply (1:Fin 2)).comp fieldcont
    unfold angularRate
    apply ContinuousOn.div _ _ (fun _ hz => (sq hz).ne')
    · exact ((((continuous_apply 0).sub continuous_const).mul cy).sub
        (((continuous_apply 1).sub continuous_const).mul cx)).continuousOn
    · exact ((((continuous_apply 0).sub continuous_const).pow 2).add
        (((continuous_apply 1).sub continuous_const).pow 2)).continuousOn
  obtain ⟨chart⟩ := disk.circle
  obtain ⟨z,hz,low⟩ := disk.compact.exists_isMinOn ⟨(chart 1).val,(chart 1).property⟩ cont
  refine ⟨angularRate A c z,?_,?_⟩
  · unfold angularRate
    rw [numerator]
    exact div_pos (mul_pos (hs _ hz.1) (geo.inward _ hz.1 (ne hz))) (sq hz)
  · rw [eq]
    exact fun _ hx => low hx

/-- Scaling any injective list of inputs in the paper's window gives a
common family of regular geometric levels. The scale bound is independent
of the index and is positive since the center belongs to the open lens. -/
theorem Lens.EnergyGeometry.scaled_nest {p : Lens.Parameters} {c : Space} (geo : EnergyGeometry p c)
    (A : Waterdrop.Family) (hA : A.H=p.H) (hs : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint A.S z)
    {ι : Type*} {v : ι→ℝ} (inj : Function.Injective v) (loc : ∀ i, v i∈Ioo 0 (1/2:ℝ))
    {σ : ℝ} (sp : 0<σ) (small : σ<2*atPoint p.H c) :
    let O := fun i => energyOval A (bottomGraph p.m p.d p.α p.θ) (σ*v i)
    PlanarDynamics.OneNest c O ∧
      ∀ i, Nonempty (Circle ≃ₜ O i) ∧ ∃ δ>0, ∀ z∈O i, δ≤angularRate A c z := by
  intro O
  have range (i : ι) : σ*v i∈Ioo 0 (atPoint p.H c) :=
    ⟨mul_pos sp (loc i).1,by linarith only [mul_lt_mul_of_pos_left (loc i).2 sp,small]⟩
  refine ⟨geo.oneNest A hA _ ((mul_right_injective₀ sp.ne').comp inj) range,?_⟩
  intro i
  refine ⟨?_,geo.angular_lower_bound A hA hs (range i)⟩
  change Nonempty (Circle ≃ₜ {z∈lensSet (bottomGraph p.m p.d p.α p.θ) | atPoint A.H z=σ*v i})
  rw [hA]
  exact (geo.levels _ (range i)).1.circle

/-- Both degree allocations use the same rational coefficients for the two
boundary edges and for the geometric statements on all positive energies. -/
theorem Pencil.guarantee_geometric_boundary_witness (D : ℕ) (hD : 12≤D) (r : Region) :
    ∃ p : Lens.Parameters, 0<p.α ∧ 0<p.θ ∧ ∃ c : Space, EnergyGeometry p c ∧
      ∃ a b S : Lens.ChordExtension.Family,
        (∀ σ : ℚ, 0<σ →
          let A := energyFamily p σ a b S
          SpeedPositive A r (bottomGraph p.m p.d p.α p.θ) ∧
          Saddle (A.field 0) leftVertex ∧ Saddle (A.field 0) rightVertex ∧
          ∃ K : Set Space, IsCompact K ∧ closure (lensSet (bottomGraph p.m p.d p.α p.θ)) ⊆ interior K ∧
            (∀ z∈K, 0<atPoint A.S z) ∧ equilibria (A.field 0) ∩ K={c,leftVertex,rightVertex}) ∧
        let f := Pencil.boundaryRead p a b S
        ∃ v : Fin (Allocation.guarantee D r) → ℝ, Function.Injective v ∧
          (∀ i, v i∈Ioo 0 (1/2:ℝ) ∧ f (v i)=0 ∧ deriv f (v i)≠0) ∧
          ∀ σ : ℚ, 0<σ → (σ:ℝ)<2*atPoint p.H c →
            let A := energyFamily p σ a b S
            let O := fun i => energyOval A (bottomGraph p.m p.d p.α p.θ) ((σ:ℝ)*v i)
            PlanarDynamics.OneNest c O ∧
              ∀ i, Nonempty (Circle ≃ₜ O i) ∧ ∃ δ>0, ∀ z∈O i, δ≤angularRate A c z := by
  obtain ⟨p,ha,ht,⟨c,geo⟩,a,b,S,pos,cross⟩ := Pencil.guarantee_boundary_witness_with
    (fun p => ∃ c, EnergyGeometry p c) (fun _ hm d _ ha cap => energy_geometry hm d ha cap) D hD r
  obtain ⟨v,inj,zeros⟩ := cross
  refine ⟨p,ha,ht,c,geo,a,b,S,?_,v,inj,zeros,?_⟩
  · intro σ hp
    have speed := pos σ hp
    exact ⟨speed,geo.field_neighborhood _ rfl speed.on_closure⟩
  · intro σ hp small
    exact geo.scaled_nest _ rfl (fun z hz => (pos σ hp).on_closure z (subset_closure hz)) inj
      (fun i => (zeros i).1) (by exact_mod_cast hp) small

end Waterdrop
