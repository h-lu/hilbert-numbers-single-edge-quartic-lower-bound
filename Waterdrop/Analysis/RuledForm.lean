module

public import Mathlib

/-! Coordinates for Green's formula on a ruled strip F(s,t)=C(t)+sV(t).
The signed Jacobian and the two tangential one-form derivatives are explicit. -/

@[expose] public noncomputable section
namespace Waterdrop.RuledGreen
open Set Filter
open scoped ContDiff Topology

abbrev XY := ℝ×ℝ
abbrev ex : XY := (1,0)
abbrev ey : XY := (0,1)

def det2 (u v : XY) := u.1*v.2-u.2*v.1

structure Form where
  P : XY→ℝ
  Q : XY→ℝ

def Form.read (w : Form) (z v : XY) := w.P z*v.1+w.Q z*v.2
def Form.curl (w : Form) (z : XY) := fderiv ℝ w.Q z ex-fderiv ℝ w.P z ey
def Form.spatial (w : Form) (z u v : XY) := fderiv ℝ w.P z u*v.1+fderiv ℝ w.Q z u*v.2

theorem linear_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : XY→L[ℝ]E) (v : XY) : l v=v.1 • l ex+v.2 • l ey := by
  rw [← l.map_smul,← l.map_smul,← map_add]
  congr 1
  ext <;> simp

theorem Form.skew (w : Form) (z u v : XY) :
    w.spatial z u v-w.spatial z v u=w.curl z*det2 u v := by
  unfold spatial curl det2
  rw [linear_coords (fderiv ℝ w.P z) u,linear_coords (fderiv ℝ w.Q z) u,
    linear_coords (fderiv ℝ w.P z) v,linear_coords (fderiv ℝ w.Q z) v]
  simp only [smul_eq_mul]
  ring

theorem Form.read_derivative (w : Form) {z v : ℝ→XY} {t : ℝ} {dz dv : XY}
    (p : DifferentiableAt ℝ w.P (z t)) (q : DifferentiableAt ℝ w.Q (z t))
    (hz : HasDerivAt z dz t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun u => w.read (z u) (v u)) (w.spatial (z t) dz (v t)+w.read (z t) dv) t := by
  have x := (p.hasFDerivAt.comp_hasDerivAt t hz).mul hv.fst
  have y := (q.hasFDerivAt.comp_hasDerivAt t hz).mul hv.snd
  convert x.add y using 1 <;> first | rfl | dsimp [Form.spatial,Form.read]; ring

def fill (C V : ℝ→XY) (q : XY) := C q.2+q.1 • V q.2
def tangent (C V : ℝ→XY) (q : XY) := deriv C q.2+q.1 • deriv V q.2
def edge (w : Form) (C V : ℝ→XY) (q : XY) := w.read (fill C V q) (tangent C V q)
def side (w : Form) (C V : ℝ→XY) (q : XY) := w.read (fill C V q) (V q.2)

theorem fill_horizontal (C V : ℝ→XY) (q : XY) :
    HasDerivAt (fun s => fill C V (s,q.2)) (V q.2) q.1 := by
  simpa [fill] using (hasDerivAt_id q.1).smul_const (V q.2)

theorem tangent_horizontal (C V : ℝ→XY) (q : XY) :
    HasDerivAt (fun s => tangent C V (s,q.2)) (deriv V q.2) q.1 := by
  simpa [tangent] using (hasDerivAt_id q.1).smul_const (deriv V q.2)

theorem fill_vertical (C V : ℝ→XY) (q : XY) (c : DifferentiableAt ℝ C q.2) (v : DifferentiableAt ℝ V q.2) :
    HasDerivAt (fun t => fill C V (q.1,t)) (tangent C V q) q.2 :=
  c.hasDerivAt.add (v.hasDerivAt.const_smul q.1)

theorem full_fill (C V : ℝ→XY) {q : XY} (c : ContDiffAt ℝ ω C q.2) (v : ContDiffAt ℝ ω V q.2) :
    ContDiffAt ℝ ω (fill C V) q :=
  (c.comp q contDiffAt_snd).add (contDiffAt_fst.smul (v.comp q contDiffAt_snd))

theorem full_tangent (C V : ℝ→XY) {q : XY} (c : ContDiffAt ℝ ω C q.2) (v : ContDiffAt ℝ ω V q.2) :
    ContDiffAt ℝ ω (tangent C V) q :=
  ((c.derivWithin (m := ω) (by simp)).comp q contDiffAt_snd).add (contDiffAt_fst.smul ((v.derivWithin (m := ω) (by simp)).comp q contDiffAt_snd))

theorem Form.smooth_read (w : Form) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z v : E→XY} {x : E} (sp : ContDiffAt ℝ ω w.P (z x)) (sq : ContDiffAt ℝ ω w.Q (z x))
    (sz : ContDiffAt ℝ ω z x) (sv : ContDiffAt ℝ ω v x) : ContDiffAt ℝ ω (fun q => w.read (z q) (v q)) x :=
  ((sp.comp x sz).mul sv.fst).add ((sq.comp x sz).mul sv.snd)

theorem det_linear (L : XY→L[ℝ]XY) : L.det=det2 (L ex) (L ey) := by
  change L.toLinearMap.det=_
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr,det2]
  ring

theorem horizontal_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : XY→E} {q : XY} {v : E}
    (sm : DifferentiableAt ℝ f q) (d : HasDerivAt (fun x => f (x,q.2)) v q.1) : fderiv ℝ f q ex=v :=
  ((sm.hasFDerivAt.comp_hasDerivAt (f := fun x => (x,q.2)) q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).unique d)

theorem vertical_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : XY→E} {q : XY} {v : E}
    (sm : DifferentiableAt ℝ f q) (d : HasDerivAt (fun t => f (q.1,t)) v q.2) : fderiv ℝ f q ey=v :=
  ((sm.hasFDerivAt.comp_hasDerivAt (f := fun t => (q.1,t)) q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).unique d)

theorem fill_det (C V : ℝ→XY) {q : XY} (c : ContDiffAt ℝ ω C q.2) (v : ContDiffAt ℝ ω V q.2) :
    (fderiv ℝ (fill C V) q).det=det2 (V q.2) (tangent C V q) := by
  have diff := (full_fill C V c v).differentiableAt (by simp)
  rw [det_linear,horizontal_fderiv diff (fill_horizontal C V q),
    vertical_fderiv diff (fill_vertical C V q (c.differentiableAt (by simp)) (v.differentiableAt (by simp)))]

theorem pullback_curl (w : Form) (C V : ℝ→XY) {q : XY}
    (c : ContDiffAt ℝ ω C q.2) (v : ContDiffAt ℝ ω V q.2)
    (p : ContDiffAt ℝ ω w.P (fill C V q)) (b : ContDiffAt ℝ ω w.Q (fill C V q)) :
    fderiv ℝ (edge w C V) q ex-fderiv ℝ (side w C V) q ey=w.curl (fill C V q)*det2 (V q.2) (tangent C V q) := by
  have dp := p.differentiableAt (by simp)
  have dq := b.differentiableAt (by simp)
  have path := full_fill C V c v
  have smEdge := (w.smooth_read p b path (full_tangent C V c v)).differentiableAt (by simp)
  have smSide := (w.smooth_read p b path (v.comp q contDiffAt_snd)).differentiableAt (by simp)
  have hed := w.read_derivative (z := fun s => fill C V (s,q.2)) (v := fun s => tangent C V (s,q.2)) dp dq (fill_horizontal C V q) (tangent_horizontal C V q)
  have hsd := w.read_derivative (z := fun t => fill C V (q.1,t)) (v := V) dp dq (fill_vertical C V q (c.differentiableAt (by simp)) (v.differentiableAt (by simp)))
    (v.differentiableAt (by simp)).hasDerivAt
  rw [horizontal_fderiv (f := edge w C V) smEdge hed,vertical_fderiv (f := side w C V) smSide hsd]
  linarith only [w.skew (fill C V q) (V q.2) (tangent C V q)]

end Waterdrop.RuledGreen
