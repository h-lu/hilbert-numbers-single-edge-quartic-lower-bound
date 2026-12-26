module

public import Waterdrop.Dynamics.OvalGreen
public import Waterdrop.Lens.EnergyBands
public import Waterdrop.Analysis.BandIntegral

@[expose] public section

/-! Uniform Stokes bounds of p. 7, for the actual independent-input
boundary and oval integrals with one set of rational coefficients. -/

noncomputable section
namespace Waterdrop.Lens.ChordExtension
open Set Filter MeasureTheory PlaneCurvature RuledGreen
open scoped ContDiff Topology NNReal ENNReal

variable {p : Parameters} {c : Space}

theorem superlevel_measurable (g : Lens.EnergyGeometry p c) (h : ℝ) :
    MeasurableSet (superlevel p h) :=
  (g.open_lens.inter (isOpen_lt continuous_const (smooth_atPoint p.H).continuous)).measurableSet

theorem energy_input_deriv (g : Lens.EnergyGeometry p c) (a b S : ChordExtension.Family) {r : Region}
    (positive : ∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S)
    {h : ℝ} (hh : h∈Ico 0 (atPoint p.H c)) (u : ℝ) :
    HasDerivAt (fun t => energyIntegral p c a b S (h,t))
      (∫ z in superlevel p h, BandIntegral.inputD (curlDensity a b S) (z,u)) u := by
  rw [show (fun t => energyIntegral p c a b S (h,t))=(fun t => ∫ z in superlevel p h, curlDensity a b S (z,t))
    from funext fun t => energy_green g a b S positive t hh]
  exact BandIntegral.input_integral g.compact_closure (superlevel_measurable g h) (fun _ hz => subset_closure hz.1)
    (fun _ hz t => smooth_density a b S _ (positive_on_closed g positive hz t).ne') u

theorem boundary_C1 (g : Lens.EnergyGeometry p c) (a b S : ChordExtension.Family) {r : Region}
    (positive : ∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S) :
    ContDiff ℝ 1 (Pencil.boundaryRead p a b S) := by
  rw [show Pencil.boundaryRead p a b S=(fun t => ∫ z in lensSet (bottomGraph p.m p.d p.α p.θ), curlDensity a b S (z,t))
    from funext (boundary_green g a b S positive)]
  exact BandIntegral.input_integral_C1 g.compact_closure g.open_lens.measurableSet subset_closure
    (fun _ hz t => smooth_density a b S _ (positive_on_closed g positive hz t).ne')

/-- Both finite differences are estimates on the actual integral, valid also
when the lower energy is positive. The same C works over the compact input set. -/
theorem energy_band_difference (g : Lens.EnergyGeometry p c) (a b S : ChordExtension.Family) {r : Region}
    (positive : ∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S) {T : Set ℝ} (tc : IsCompact T) :
    let Φ := energyIntegral p c a b S
    ∃ d>0, d≤atPoint p.H c ∧ ∃ C≥0, ∀ t∈T, ∀ l h : ℝ, 0≤l → l<h → h<d →
      |Φ (h,t)-Φ (l,t)|≤C*ProductBand.modulus l h ∧
      |deriv (fun u => Φ (h,u)) t-deriv (fun u => Φ (l,u)) t|≤C*ProductBand.modulus l h := by
  intro Φ
  let Ω := lensSet (bottomGraph p.m p.d p.α p.θ)
  let k := curlDensity a b S
  let H := atPoint p.H
  have sm (z : Space) (hz : z∈closure Ω) (t : ℝ) : ContDiffAt ℝ ω k (z,t) :=
    smooth_density a b S _ (positive_on_closed g positive hz t).ne'
  obtain ⟨A,ap,bounds⟩ := BandIntegral.uniform_norms g.compact_closure tc (fun z hz t _ => sm z hz t)
  obtain ⟨δ,hδ,M,volumeBound⟩ := g.band_volume
  refine ⟨min δ (H c),lt_min hδ (g.positive c g.center_mem),min_le_right ..,A*(M:ℝ),mul_nonneg ap M.2,?_⟩
  intro t ht l h hl lh hd
  have height : h<H c := hd.trans_le (min_le_right ..)
  have locH : h∈Ico 0 (atPoint p.H c) := ⟨hl.trans lh.le,height⟩
  have locL : l∈Ico 0 (atPoint p.H c) := ⟨hl,lh.trans height⟩
  have cost : volume.real (BandCover.band Ω H l h)≤(M:ℝ)*ProductBand.modulus l h := by
    have inequality := volumeBound l h hl lh (hd.le.trans (min_le_left ..))
    have realBound := ENNReal.toReal_mono (by finiteness) inequality
    simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal (ProductBand.modulus_nonneg lh.le)] using realBound
  have compare (f : Space→ℝ) (cont : ContinuousOn f (closure Ω)) (bound : ∀ z∈Ω, |f z|≤A) :
      |(∫ z in superlevel p h, f z)-(∫ z in superlevel p l, f z)|≤(A*(M:ℝ))*ProductBand.modulus l h := by
    rw [abs_sub_comm,mul_assoc]
    exact (BandIntegral.difference (μ := volume) lh.le g.open_lens.measurableSet (smooth_atPoint p.H).continuous
      subset_closure g.compact_closure cont bound).trans (mul_le_mul_of_nonneg_left cost ap)
  constructor
  · rw [show Φ (h,t)=_ from energy_green g a b S positive t locH,show Φ (l,t)=_ from energy_green g a b S positive t locL]
    exact compare _ (fun z hz => ((sm z hz t).continuousAt.comp (f := fun z : Space => (z,t))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt) (fun z hz => (bounds z (subset_closure hz) t ht).1)
  · rw [(energy_input_deriv g a b S positive locH t).deriv,(energy_input_deriv g a b S positive locL t).deriv]
    exact compare _ (fun z hz => ((BandIntegral.smooth_inputD (sm z hz t)).continuousAt.comp
      (f := fun z : Space => (z,t)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt)
      (fun z hz => (bounds z (subset_closure hz) t ht).2)

/-- The three uniform estimates of p. 7 on any compact independent-input set.
Energy differentiation is taken at a regular level before the diagonal substitution. -/
theorem uniform_stokes (g : Lens.EnergyGeometry p c) (a b S : ChordExtension.Family) {r : Region}
    (positive : ∀ x y u : ℝ, Pencil.speedRegion r p x y → 0<atInput x y u S) {T : Set ℝ} (tc : IsCompact T) :
    let Φ := energyIntegral p c a b S
    ∃ d>0, d≤atPoint p.H c ∧ ∃ C≥0, ∀ t∈T, ∀ h∈Ioo 0 d,
      DifferentiableAt ℝ Φ (h,t) ∧
      |Φ (h,t)-Φ (0,t)|≤C*h*(1+|Real.log h|) ∧
      |fderiv ℝ Φ (h,t) (0,1)-deriv (fun u => Φ (0,u)) t|≤C*h*(1+|Real.log h|) ∧
      |fderiv ℝ Φ (h,t) (1,0)|≤C*(1+|Real.log h|) := by
  intro Φ
  obtain ⟨d,dp,cap,C,cp,all⟩ := energy_band_difference g a b S positive tc
  refine ⟨d,dp,cap,C,cp,?_⟩
  intro t ht h hh
  have inside : h∈Ioo 0 (atPoint p.H c) := ⟨hh.1,hh.2.trans_le cap⟩
  have dom := (isOpen_Ioo.prod (isOpen_univ : IsOpen (univ : Set ℝ))).mem_nhds (show (h,t)∈Ioo 0 (atPoint p.H c) ×ˢ univ from ⟨inside,mem_univ _⟩)
  have diff : DifferentiableAt ℝ Φ (h,t) := ((smooth_energyIntegral g a b S positive).contDiffAt dom).differentiableAt (by simp)
  have dy : HasDerivAt (fun u => Φ (h,u)) (fderiv ℝ Φ (h,t) (0,1)) t :=
    diff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t h).prodMk (hasDerivAt_id t))
  have dx : HasDerivAt (fun u => Φ (u,t)) (fderiv ℝ Φ (h,t) (1,0)) h :=
    diff.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x,t)) h ((hasDerivAt_id h).prodMk (hasDerivAt_const h t))
  have zero := all t ht 0 h le_rfl hh.1 hh.2
  simp only [ProductBand.modulus,ite_true,sub_zero,← mul_assoc] at zero
  exact ⟨diff,zero.1,dy.deriv ▸ zero.2,BandIntegral.slope_bound dx (by
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hh.2).filter_mono nhdsWithin_le_nhds] with b hb hd
    have estimate := (all t ht h b hh.1.le hb hd).1
    simpa only [ProductBand.modulus,ite_eq_right hh.1.ne',mul_comm (b-h),mul_assoc] using estimate)⟩

end Waterdrop.Lens.ChordExtension
