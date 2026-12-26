module

public import Waterdrop.Lens.VertexSaddle
public import Waterdrop.Analysis.WeightedHamiltonian

@[expose] public section

/-! Critical points on the closed deformed lens and the complete positive
level sets of its physical Hamiltonian (Appendix D.1). -/

noncomputable section
namespace Waterdrop.Lens
open Set Filter Hilbert16Target PlaneCurvature ConvexLevels ChordExtension
open scoped ContDiff
open scoped Topology

def leftVertex : Hilbert16Target.Plane := ![-1,0]
def rightVertex : Hilbert16Target.Plane := ![1,0]

theorem chord_critical_iff (p : Parameters) (z : Hilbert16Target.Plane) (hz : z 1=0) :
    Critical p.H z ↔ atPoint p.Δ z=0 := by
  simp [Critical,Parameters.H,atPoint,toReal,MvPolynomial.pderiv_X,hz]

/-- Geometry of the entire unperturbed period annulus up to the separate
question of parametrization by the Hamiltonian flow. -/
structure EnergyGeometry (p : Parameters) (c : Hilbert16Target.Plane) : Prop where
  open_lens : IsOpen (lensSet (bottomGraph p.m p.d p.α p.θ))
  compact_closure : IsCompact (closure (lensSet (bottomGraph p.m p.d p.α p.θ)))
  analytic_bottom : ∀ x∈Icc (-1:ℝ) 1, ContDiffAt ℝ ω (bottomGraph p.m p.d p.α p.θ) x
  smooth_bottom : ContDiffOn ℝ 2 (bottomGraph p.m p.d p.α p.θ) (Icc (-1:ℝ) 1)
  endpoints : bottomGraph p.m p.d p.α p.θ (-1)=0 ∧ bottomGraph p.m p.d p.α p.θ 1=0
  negative : ∀ x∈Ioo (-1:ℝ) 1, bottomGraph p.m p.d p.α p.θ x<0
  center_mem : c∈lensSet (bottomGraph p.m p.d p.α p.θ)
  center_critical : Critical p.H c
  center_curvature : NegativeCurvature (atPoint p.H) c
  transverse_vertices : atPoint (MvPolynomial.pderiv 0 p.Δ) leftVertex ≠ 0 ∧
    atPoint (MvPolynomial.pderiv 0 p.Δ) rightVertex ≠ 0
  positive : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), 0<atPoint p.H z
  boundary_zero : ∀ z∈frontier (lensSet (bottomGraph p.m p.d p.α p.θ)), atPoint p.H z=0
  strict_max : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), z≠c → atPoint p.H z<atPoint p.H c
  inward : ∀ z∈lensSet (bottomGraph p.m p.d p.α p.θ), z≠c →
    0<atPoint (MvPolynomial.pderiv 0 p.H) z*(c 0-z 0)+atPoint (MvPolynomial.pderiv 1 p.H) z*(c 1-z 1)
  closed_critical : {z ∈ closure (lensSet (bottomGraph p.m p.d p.α p.θ)) | Critical p.H z} =
    {c,leftVertex,rightVertex}
  levels : ∀ h∈Ioo 0 (atPoint p.H c),
    DiskLevel (lensSet (bottomGraph p.m p.d p.α p.θ)) (atPoint p.H) c h ∧
      ∀ z∈level (lensSet (bottomGraph p.m p.d p.α p.θ)) (atPoint p.H) h,
        atPoint (MvPolynomial.pderiv 0 p.H) z≠0 ∨ atPoint (MvPolynomial.pderiv 1 p.H) z≠0

theorem energy_geometry {m : ℕ} (hm : 2 ≤ m) (d : ℕ) {α : ℚ} (ha : 0<α) (cap : α<1) :
    ∃ T>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<T → ∃ c, EnergyGeometry ⟨m,d,α,θ⟩ c := by
  obtain ⟨b,k,hk,low,T,tp,tilts⟩ := gap_box_threshold hm d ha cap
  obtain ⟨G,gp,graphs⟩ := graph_geometry hm d ha cap
  obtain ⟨J,jp,chords⟩ := chord_gap_threshold hm d ha cap
  refine ⟨min T (min G J),lt_min tp (lt_min gp jp),?_⟩
  intro θ ht hθ
  let p := Parameters.mk m d α θ
  let g := bottomGraph m d α θ
  let Ω := lensSet g
  let H := atPoint p.H
  let K := lensBox b ∩ {z : Space | z 1<0}
  obtain ⟨graph,gl,gr,strict,neg,inside⟩ := graphs θ ht (lt_min_iff.mp (lt_min_iff.mp hθ).2).1
  change g (-1)=0 at gl
  change g 1=0 at gr
  obtain ⟨_,chord,cl,cr⟩ := chords θ ht (lt_min_iff.mp (lt_min_iff.mp hθ).2).2
  have sm (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : ContinuousAt g x := (graph x hx).1.continuousAt
  have op := lens_open (g := g) (fun x hx => sm x (Ioo_subset_Icc_self hx))
  have nonemp := lens_nonempty (g := g) (neg 0 (by norm_num))
  have closure_eq := lens_closure (fun x hx => (sm x hx).continuousWithinAt) strict.convexOn nonemp
  have box {z : Space} (hz : z∈closure Ω) : z∈lensBox b := by
    obtain ⟨hx,hy,top⟩ := (show z∈graphStrip g by rwa [← closure_eq])
    exact mem_lensBox.mpr ⟨hx,(low _ hx).trans ((base_le_graph hm ha _ (graph _ hx).2.2.2.1).trans hy),top⟩
  have bd : Bornology.IsBounded Ω :=
    (isCompact_Icc (α := Space) (a := ![-1,b]) (b := ![1,0])).isBounded.subset (fun _ hz => box (subset_closure hz))
  have cont : Continuous H := ((AnalyticOnNhd.eval_mvPolynomial (toReal p.H)).contDiff (n := 1)).continuous
  have val (z : Space) : H z= -z 1*point (z 0) (z 1) p.Δ :=
    (atPoint_eq_point ..).trans (eval_coordinates ..).2.2
  have pos (z : Space) (hz : z∈Ω) : 0<H z := by
    change 0<atPoint p.H z
    rw [atPoint_eq_point]
    exact (inside _ hz.1 _ hz.2).2.2
  have x_open (z : Space) (hz : z∈graphStrip g) (hy : z 1<0) : z 0∈Ioo (-1:ℝ) 1 := by
    constructor
    · exact lt_of_le_of_ne hz.1.1 (fun e => by have q := hz.2.1; rw [← e,gl] at q; exact hy.not_ge q)
    · exact lt_of_le_of_ne hz.1.2 (fun e => by have q := hz.2.1; rw [e,gr] at q; exact hy.not_ge q)
  have edge (z : Space) (hz : z∈frontier Ω) : H z=0 := by
    have strip : z∈graphStrip g := closure_eq ▸ hz.1
    by_cases hy : z 1=0
    · simp [val,hy]
    have top := lt_of_le_of_ne strip.2.2 hy
    have x := x_open z strip top
    have bot : g (z 0)=z 1 := strip.2.1.eq_of_not_lt (fun h => hz.2 (op.interior_eq.symm ▸ ⟨x,h,top⟩))
    rw [val,← bot,(graph _ strip.1).2.2.2.2.1,mul_zero]
  have cvK : Convex ℝ K := (convex_Icc ..).inter (convex_halfSpace_lt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).isLinear 0)
  have below (z : Space) (hz : z∈K) : z 1<0 := hz.2
  have inK {z : Space} (hz : z∈Ω) : z∈K := ⟨box (subset_closure hz),hz.2.2⟩
  obtain ⟨strictTilt,curvature⟩ := tilts θ ht (lt_min_iff.mp hθ).1
  have tilt := strictTilt.subset (fun _ (hz : _∈K) => hz.1) cvK
  have conc {h : ℝ} (hh : 0≤h) : StrictConcaveOn ℝ K (fun z => weight k z*(H z-h)) := by
    apply weighted_level tilt below _ hh
    intro z _
    rw [val,gap_coordinates hm d ha θ]
  have strict_at {z : Space} (hz : z∈K) (hpos : 0≤H z) (cr : Critical p.H z) :=
    critical_strict_max hk hz below (conc hpos) cr
  obtain ⟨c,hc,maxim⟩ := bd.isCompact_closure.exists_isMaxOn nonemp.closure cont.continuousOn
  obtain ⟨w,hw⟩ := nonemp
  have hcpos := (pos w hw).trans_le (maxim (subset_closure hw))
  have cin : c∈Ω := by
    by_contra no
    have he := edge c ⟨hc,fun h => no (interior_subset h)⟩
    exact hcpos.ne' he
  have cc : Critical p.H c := critical_of_localMax (maxim.isLocalMax
    (Filter.mem_of_superset (op.mem_nhds cin) subset_closure))
  have smax := strict_at (inK cin) hcpos.le cc
  have only {z : Space} (hz : z∈K) (hpos : 0≤H z) (cr : Critical p.H z) : z=c := by
    by_contra ne
    exact (smax z hz ne).asymm (strict_at hz hpos cr c (inK cin) (Ne.symm ne))
  have vert (v : Space) (hx : v 0=(-1:ℝ) ∨ v 0=1) (hy : v 1=0) :
      v∈closure Ω ∧ Critical p.H v := by
    refine ⟨?_,(chord_critical_iff p v hy).2 ?_⟩
    · change v∈closure (lensSet g)
      rw [closure_eq]
      rcases hx with hx|hx <;> simp [graphStrip,hx,hy,gl,gr]
    · rw [atPoint_eq_point,hy]
      rcases hx with hx|hx
      · simpa [hx] using cl
      · simpa [hx] using cr
  have readΔ (z : Space) : atPoint p.Δ z=gap (baseGraph m α) (toReal (gapPerturbation m d α)) θ z :=
    (atPoint_eq_point ..).trans (gap_coordinates hm d ha θ z)
  have Hprod (z : Space) : H z= -z 1*MvPolynomial.eval z (toReal p.Δ) := by rw [val,← atPoint_eq_point]; rfl
  have bend : NegativeCurvature H c := by
    refine energy_negative_curvature hk cin.2.2 ?_ Hprod ?_ ?_
    · change 0<atPoint p.Δ c
      rw [atPoint_eq_point]
      exact (inside _ cin.1 _ cin.2).2.1
    · intro v
      have d := atPoint_ray p.H c v 0
      simpa only [ray_zero,cc.1,cc.2,zero_mul,add_zero] using d
    · have eq : (fun w : Space => (1-k*w 1)*MvPolynomial.eval w (toReal p.Δ)) =
          tilted (baseGraph m α) (toReal (gapPerturbation m d α)) k θ := by
        funext w
        change (1-k*w 1)*atPoint p.Δ w=_
        rw [readΔ]
        rfl
      rw [eq]
      exact curvature c (box (subset_closure cin))
  have vl := vert leftVertex (.inl rfl) rfl
  have vr := vert rightVertex (.inr rfl) rfl
  have distinct : leftVertex≠rightVertex := by
    intro eq
    have h := congrFun eq 0
    norm_num [leftVertex,rightVertex] at h
  have zl := (chord_critical_iff p leftVertex rfl).1 vl.2
  have zr := (chord_critical_iff p rightVertex rfl).1 vr.2
  have tl := chord_end_regular hm ha strictTilt (box vl.1) (box vr.1) distinct.symm rfl rfl zl zr
  have tr := chord_end_regular hm ha strictTilt (box vr.1) (box vl.1) distinct rfl rfl zr zl
  have smooth : ContDiffOn ℝ 2 g (Icc (-1:ℝ) 1) := fun x hx =>
    ((graph x hx).1.of_le (by simp)).contDiffWithinAt
  refine ⟨c,op,bd.isCompact_closure,fun x hx => (graph x hx).1,smooth,⟨gl,gr⟩,neg,cin,cc,bend,⟨tl,tr⟩,pos,edge,
    fun z hz => smax z (inK hz),?_,?_,?_⟩
  · intro z hz ne
    exact inward_derivative_pos hk (inK hz) (inK cin) below (smax z (inK hz) ne) (conc (pos z hz).le)
  · ext z
    constructor
    · rintro ⟨hz,crit⟩
      have strip : z∈graphStrip g := closure_eq ▸ hz
      by_cases hy : z 1=0
      · have dz := (chord_critical_iff p z hy).mp crit
        rw [atPoint_eq_point,hy] at dz
        have ends : z 0=(-1:ℝ) ∨ z 0=1 := by
          by_contra! n
          exact (chord _ ⟨lt_of_le_of_ne strip.1.1 n.1.symm,lt_of_le_of_ne strip.1.2 n.2⟩).ne' dz
        rcases ends with l|r
        · exact Or.inr (Or.inl (by funext i; fin_cases i; exact l; exact hy))
        · exact Or.inr (Or.inr (by funext i; fin_cases i; exact r; exact hy))
      · apply Or.inl
        have hp : 0≤H z := by
          by_cases inside : z∈Ω
          · exact (pos z inside).le
          · exact (edge z ⟨hz,fun h => inside (interior_subset h)⟩).ge
        exact only ⟨box hz,lt_of_le_of_ne strip.2.2 hy⟩ hp crit
    · rintro (rfl|rfl|rfl)
      · exact ⟨subset_closure cin,cc⟩
      · exact vert _ (.inl rfl) rfl
      · exact vert _ (.inr rfl) rfl
  · intro h hh
    refine ⟨disk_level op bd cont edge cin hh (fun z hz => weight_pos hk hz.2.2)
      ((conc hh.1.le).subset (fun _ => inK) (lens_convex strict.convexOn)).concaveOn,?_⟩
    intro z hz
    by_contra! both
    have valz : H z=h := hz.2
    have eq := only (inK hz.1) (valz.symm ▸ hh.1.le) both
    exact hh.2.ne (hz.2.symm.trans (congrArg H eq))

end Waterdrop.Lens
