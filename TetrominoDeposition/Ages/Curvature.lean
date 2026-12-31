/-
Le Chen. Upper bounds, scaling and strictness for the symmetric speed increment. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.ScoreInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a γ C u h k t : ℝ}

lemma curvature_zero (X : Diagram Ω) (u : ℝ) : X.curvature u 0 = 0 := by
  simp only [curvature, add_zero, sub_zero]
  ring

lemma curvature_scale (hs : X.SpeedInput a γ C) (ht : t ∈ Icc (0:ℝ) 1) (u h : ℝ) :
    X.curvature u (t*h) ≤ t * X.curvature u h := by
  have hmix (z : ℝ) := hs.1.2 (mem_univ z) (mem_univ u) ht.1
    (sub_nonneg.mpr ht.2) (show t+(1-t)=1 by ring)
  have hb := hmix (u+h)
  have hc := hmix (u-h)
  simp only [smul_eq_mul] at hb hc
  rw [show t*(u+h)+(1-t)*u = u+t*h by ring] at hb
  rw [show t*(u-h)+(1-t)*u = u-t*h by ring] at hc
  unfold curvature
  linarith only [hb,hc]

lemma curvature_step (hs : X.SpeedInput a γ C) (u : ℝ) (hle : h ≤ k) :
    X.curvature u k ≤ X.curvature u h + (k-h) := by
  have h₁ := (abs_le.mp (hs.2.2.2.1 (u+k) (u+h))).2
  have h₂ := (abs_le.mp (hs.2.2.2.1 (u-k) (u-h))).2
  rw [show u+k-(u+h) = k-h by ring,abs_of_nonneg (sub_nonneg.mpr hle)] at h₁
  rw [show u-k-(u-h) = -(k-h) by ring,abs_neg,abs_of_nonneg (sub_nonneg.mpr hle)] at h₂
  unfold curvature
  linarith only [h₁,h₂]

lemma curvature_le (hs : X.SpeedInput a γ C) (u : ℝ) (hh : 0 ≤ h) :
    X.curvature u h ≤ h := by
  simpa only [curvature_zero,zero_add,sub_zero] using curvature_step hs u hh

lemma curvature_pos (hs : X.SpeedInput a γ C) (hu : |u| ≤ a)
    (hh : h ∈ Ioo (0:ℝ) a) : 0 < X.curvature u h := by
  have h₁ : u+h ∈ Icc (-4*a) (4*a) := by
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,hh.1,hh.2]
  have h₂ : u-h ∈ Icc (-4*a) (4*a) := by
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,hh.1,hh.2]
  have h₃ := hs.2.1.2 h₁ h₂ (show u+h ≠ u-h by linarith only [hh.1])
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  simp only [smul_eq_mul] at h₃
  rw [show 1/2*(u+h)+1/2*(u-h) = u by ring] at h₃
  unfold curvature
  linarith only [h₃]

end Diagram

end TetrominoDeposition.Ages
