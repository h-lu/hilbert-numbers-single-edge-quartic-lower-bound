module

public import Waterdrop.Analysis.PlaneSegments

/-! A polar parametrization of the whole boundary of a bounded open convex
planar set about an interior point. The positive horizontal ray is a section
encountered exactly once in a geometric turn. -/

@[expose] public noncomputable section
namespace Waterdrop.PolarBoundary
open Set Function Metric Bornology PlaneCurvature
open scoped Topology ContDiff

structure Domain (U : Set Space) (c : Space) : Prop where
  isOpen : IsOpen U
  convex : Convex ℝ U
  bounded : IsBounded U
  center : c∈U

def direction (t : ℝ) : Space := ![Real.cos t,Real.sin t]

@[fun_prop] theorem smooth_direction : ContDiff ℝ ω direction := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

theorem direction_ne (t : ℝ) : direction t≠0 := by
  intro zero
  have x : Real.cos t=0 := congrFun zero 0
  have y : Real.sin t=0 := congrFun zero 1
  have q := Real.sin_sq_add_cos_sq t
  simp [x,y] at q

theorem direction_periodic : Periodic direction (2*Real.pi) := by
  intro t
  funext i
  fin_cases i
  · exact Real.cos_periodic t
  · exact Real.sin_periodic t

def place (c : Space) (t r : ℝ) : Space := c+r • direction t

def centered (U : Set Space) (c : Space) : Set Space := (Homeomorph.addLeft c) ⁻¹' U

def radius (U : Set Space) (c : Space) (t : ℝ) : ℝ := (gauge (centered U c) (direction t))⁻¹

def path (U : Set Space) (c : Space) (t : ℝ) : Space := place c t (radius U c t)

theorem Domain.centered_domain {U : Set Space} {c : Space} (d : Domain U c) :
    Domain (centered U c) 0 := by
  let f := Homeomorph.addLeft c
  refine ⟨d.isOpen.preimage f.continuous,?_,?_,?_⟩
  · intro x hx y hy a b ha hb hab
    have mix : c+(a • x+b • y)=a • (c+x)+b • (c+y) := by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]
    change c+(a • x+b • y)∈U
    rw [mix]
    exact d.convex (show c+x∈U from hx) (show c+y∈U from hy) ha hb hab
  · exact (f.isCompact_preimage.2 d.bounded.isCompact_closure).isBounded.subset
      (preimage_mono subset_closure)
  · change c+0∈U
    simpa using d.center

theorem Domain.gauge_pos_direction {U : Set Space} {c : Space} (d : Domain U c) (t : ℝ) :
    0<gauge (centered U c) (direction t) := by
  have g := d.centered_domain
  exact (gauge_pos (absorbent_nhds_zero (g.isOpen.mem_nhds g.center))
    (NormedSpace.isVonNBounded_of_isBounded ℝ g.bounded)).2 (direction_ne t)

theorem Domain.radius_pos {U : Set Space} {c : Space} (d : Domain U c) (t : ℝ) : 0<radius U c t :=
  inv_pos.mpr (d.gauge_pos_direction t)

theorem Domain.continuous_radius {U : Set Space} {c : Space} (d : Domain U c) : Continuous (radius U c) := by
  have g := d.centered_domain
  exact ((continuous_gauge g.convex (g.isOpen.mem_nhds g.center)).comp smooth_direction.continuous).inv₀
    (fun t => (d.gauge_pos_direction t).ne')

/-- Each ray has exactly one positive boundary radius. -/
theorem Domain.on_ray {U : Set Space} {c : Space} (d : Domain U c) (t : ℝ) {r : ℝ} (hr : 0≤r) :
    place c t r∈frontier U ↔ r=radius U c t := by
  have g := d.centered_domain
  change r • direction t ∈ (Homeomorph.addLeft c) ⁻¹' frontier U ↔ _
  rw [Homeomorph.preimage_frontier]
  change r • direction t ∈ frontier (centered U c) ↔ _
  rw [← gauge_eq_one_iff_mem_frontier g.convex (g.isOpen.mem_nhds g.center),gauge_smul_of_nonneg hr]
  change r*gauge (centered U c) (direction t)=1 ↔ r=(gauge (centered U c) (direction t))⁻¹
  rw [← eq_div_iff (d.gauge_pos_direction t).ne',one_div]

theorem path_periodic (U : Set Space) (c : Space) : Periodic (path U c) (2*Real.pi) := by
  intro t
  simp only [path,place,radius,direction_periodic t]

theorem Domain.range_path {U : Set Space} {c : Space} (d : Domain U c) : range (path U c)=frontier U := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t,rfl⟩
    exact (d.on_ray t (d.radius_pos t).le).2 rfl
  · intro z hz
    let q : ℂ := ⟨z 0-c 0,z 1-c 1⟩
    have polar : place c q.arg ‖q‖=z := by
      funext i
      fin_cases i
      · change c 0+‖q‖*Real.cos q.arg=z 0
        rw [Complex.norm_mul_cos_arg]; dsimp [q]; ring
      · change c 1+‖q‖*Real.sin q.arg=z 1
        rw [Complex.norm_mul_sin_arg]; dsimp [q]; ring
    have r := (d.on_ray q.arg (norm_nonneg q)).1 (polar.symm ▸ hz)
    exact ⟨q.arg,by change place c q.arg (radius U c q.arg)=z; rwa [← r]⟩

def sectionRay (c : Space) : Set Space := {z | z 1=c 1 ∧ c 0<z 0}

theorem Domain.path_zero_section {U : Set Space} {c : Space} (d : Domain U c) :
    path U c 0∈sectionRay c := by
  change c 1+radius U c 0*Real.sin 0=c 1 ∧ c 0<c 0+radius U c 0*Real.cos 0
  simpa using d.radius_pos 0

theorem Domain.path_avoids {U : Set Space} {c : Space} (d : Domain U c) {t : ℝ}
    (ht : t∈Ioo 0 (2*Real.pi)) : path U c t∉closure (sectionRay c) := by
  have box : closure (sectionRay c) ⊆ {z : Space | z 1=c 1 ∧ c 0≤z 0} :=
    closure_minimal (fun _ hz => ⟨hz.1,hz.2.le⟩)
      ((isClosed_eq (continuous_apply 1) continuous_const).inter (isClosed_le continuous_const (continuous_apply 0)))
  intro h
  obtain ⟨y,x⟩ := box h
  change c 1+radius U c t*Real.sin t=c 1 at y
  change c 0≤c 0+radius U c t*Real.cos t at x
  have sy : Real.sin t=0 := (mul_eq_zero.mp (by linarith only [y] : radius U c t*Real.sin t=0)).resolve_left
    (d.radius_pos t).ne'
  have cx : 0≤Real.cos t := nonneg_of_mul_nonneg_right (by linarith only [x]) (d.radius_pos t)
  have eq : Real.cos t=1 := ((Real.sin_eq_zero_iff_cos_eq.mp sy).resolve_right (by intro h; linarith))
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff t).1 eq
  have per := mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos
  have npos : 0<(n:ℝ) := pos_of_mul_pos_left (hn ▸ ht.1) per.le
  have nlt : (n:ℝ)<1 := (mul_lt_mul_iff_left₀ per).mp (by simpa [hn] using ht.2)
  have nz : (0:ℤ)<n := by exact_mod_cast npos
  have no : n<1 := by exact_mod_cast nlt
  omega

end Waterdrop.PolarBoundary
