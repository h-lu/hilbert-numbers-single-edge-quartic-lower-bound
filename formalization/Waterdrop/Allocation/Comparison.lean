module

public import Waterdrop.Allocation.Coefficient

/-! The four polynomial comparisons in Appendix F and the increasing left
branch of the L=3 objective. -/

@[expose] public noncomputable section
namespace Waterdrop.Allocation
open Set Waterdrop.Certificate

def leftTriple : Quartic := ⟨0,0,36/64,-124/64,-7/64⟩

theorem leftTriple_identity (z : ℝ) :
    leftTriple.value z = nodeLimit z*(widthLimit z+nodeLimit z/4) := by
  norm_num [leftTriple, nodeLimit, widthLimit, Quartic.value]
  ring

theorem leftTriple_increasing : StrictMonoOn leftTriple.value (Icc (0:ℝ) (1/6)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun x _ => (leftTriple.hasDerivAt x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(leftTriple.hasDerivAt x).deriv]
  have he : leftTriple.slope.value x = x*(18-93*x-7*x^2)/16 := by
    norm_num [leftTriple, Quartic.slope, Quartic.value]
    ring
  rw [he]
  have hx' := mul_self_le_mul_self hx.1.le hx.2.le
  exact div_pos (mul_pos hx.1 (by nlinarith [hx.2])) (by norm_num)

theorem comparison_identities (z : ℝ) :
    uniformTwo.value z = nodeLimit z*(widthLimit z-nodeLimit z/4) ∧
    uniformThree.value z = (35*z^2-30*z+1)*(43*z^2-14*z+1)/64 ∧
    fourthLeft.value z = nodeLimit z*(widthLimit z+3*nodeLimit z/4) -
      z^2*nodeLimit z+(z^2)^2/2 ∧
    fourthRight.value z = nodeLimit z*(widthLimit z+3*nodeLimit z/4) -
      (z^2+(7*z-1)^2/2)*nodeLimit z+(z^2+(7*z-1)^2/2)^2/2 := by
  norm_num [nodeLimit,widthLimit,uniformTwo,uniformThree,fourthLeft,fourthRight,Quartic.value]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem below_of_check (p : Quartic) {a b y : ℚ} {d : ℕ} {x : ℝ}
    (test : p.check .below y d a b = true) (hx : x ∈ Icc (a : ℝ) (b : ℝ)) :
    p.value x < (y : ℝ) := p.check_sound .below y test hx

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
/-- All four strict inequalities hold on the full closed real intervals.
Subdivision can concentrate near the narrow uniform-three maximum. -/
theorem appendixF_bounds :
    (∀ z ∈ Icc (0:ℝ) (1/4), uniformTwo.value z < 13/2000) ∧
    (∀ z ∈ Icc (1/6:ℝ) (1/5), uniformThree.value z < 66342517/10^10) ∧
    (∀ z ∈ Icc (0:ℝ) (1/7), fourthLeft.value z < 331/50000) ∧
    (∀ z ∈ Icc (1/7:ℝ) (1/6), fourthRight.value z < 331/50000) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro z hz
  · have h := below_of_check uniformTwo (a := 0) (b := 1/4) (y := 13/2000) (d := 12)
        (by decide +kernel) (x := z) (by push_cast; exact hz)
    norm_num at h ⊢
    exact h
  · have h := below_of_check uniformThree (a := 1/6) (b := 1/5)
        (y := 66342517/10^10) (d := 20) (by decide +kernel) (x := z) (by push_cast; exact hz)
    norm_num at h ⊢
    exact h
  · have h := below_of_check fourthLeft (a := 0) (b := 1/7) (y := 331/50000) (d := 12)
        (by decide +kernel) (x := z) (by push_cast; exact hz)
    norm_num at h ⊢
    exact h
  · have h := below_of_check fourthRight (a := 1/7) (b := 1/6) (y := 331/50000) (d := 12)
        (by decide +kernel) (x := z) (by push_cast; exact hz)
    norm_num at h ⊢
    exact h

theorem comparison_below_witness :
    leftTriple.value (1/6) = 545/82944 ∧ leftTriple.value (1/6) < 263993/39337984 ∧
    (13:ℝ)/2000 < 263993/39337984 ∧ (66342517:ℝ)/10^10 < 263993/39337984 ∧
    (331:ℝ)/50000 < 263993/39337984 := by
  norm_num [leftTriple, Quartic.value]

end Waterdrop.Allocation
