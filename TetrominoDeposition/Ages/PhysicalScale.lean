/-
Le Chen. The speed difference and its derivative in physical units. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreInput
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {a γ C u : ℝ}

lemma physicalGap_scale (X : Diagram Ω) (u : ℝ) :
    X.physicalGap u = X.d * (X.speed (X.d*u) - X.speed 0) := by
  have hd : 0 < X.d := Real.sqrt_pos.mpr X.pos
  simp only [physicalGap, speed, mul_div_cancel_left₀ _ hd.ne', zero_div,
    sub_sub_sub_cancel_right, mul_sub, mul_div_cancel₀ _ hd.ne']

/-- Convexity at the midpoint of opposite slopes gives the minimum at zero. -/
lemma speed_minimum (hs : X.SpeedInput a γ C) (u : ℝ) : X.speed 0 ≤ X.speed u := by
  have h := hs.1.2 (mem_univ u) (mem_univ (-u))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, hs.2.2.1] at h
  rw [show 1/2*u + 1/2*(-u) = 0 by ring] at h
  linarith only [h]

lemma speed_deriv_zero (hs : X.SpeedInput a γ C) : deriv X.speed 0 = 0 := by
  have h : IsLocalMin X.speed 0 := Eventually.of_forall (speed_minimum hs)
  exact h.deriv_eq_zero

lemma physicalGap_nonneg (hs : X.SpeedInput a γ C) (u : ℝ) : 0 ≤ X.physicalGap u := by
  rw [physicalGap_scale]
  exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (speed_minimum hs _))

lemma physicalGap_hasDerivAt (hs : X.SpeedInput a γ C) (ha : 0 < a)
    (hu : |X.d*u| ≤ a) :
    HasDerivAt X.physicalGap ((X.α : ℝ) * deriv X.speed (X.d*u)) u := by
  have hd := (hs.2.2.2.2.2 (X.d*u) (by linarith only [ha,hu])).1.hasDerivAt
  have hl : HasDerivAt (fun t => X.d*t) X.d u := by
    simpa only [mul_one] using (hasDerivAt_id' u).const_mul X.d
  have h := ((hd.comp u hl).sub_const (X.speed 0)).const_mul X.d
  have he (z : ℝ) : X.d * (z * X.d) = (X.α : ℝ) * z := by
    rw [mul_comm z, ← mul_assoc, ← sq, d, Real.sq_sqrt X.pos.le]
  rw [he] at h
  rw [show X.physicalGap = fun t => X.d * (X.speed (X.d*t) - X.speed 0) from
    funext X.physicalGap_scale]
  exact h

end TetrominoDeposition.Ages.Diagram
