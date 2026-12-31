/-
Le Chen. The stay bounds the loss, and only an exit can cause it. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalThreshold
public import TetrominoDeposition.Endgame.LocalFirst

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}
  {w : Ω × Profile ℝ}

def lossBand (A v : ℝ) := band A + 2*|v|

lemma lossBand_pos (A v : ℝ) : 0 < lossBand A v := by
  unfold lossBand
  linarith [band_one A,abs_nonneg v]

omit [MeasurableSpace Ω] in
lemma loss_bound (hA : 1 ≤ A) (ht : Sized D A t) (hs : s ≤ 2*(t:Time))
    (hz : 1 ≤ z) (hw : Safe D A t s y z w) (hm : 0 ≤ m) (k : Cut) :
    |D.loss k s y m w| ≤ lossBand A D.v * t * z := by
  have hg := (le_abs_self _).trans (gain_norm hA ht hz hw)
  have hb := band_one A
  have h₁ := mul_le_mul_of_nonneg_right ht.2.1 (show 0 ≤ band A * z by positivity)
  have h₂ : (s:ℝ)*D.v ≤ 2*|D.v| * t*z := by
    have hs' : (s:ℝ) ≤ 2*(t:ℝ) := by
      rw [← NNReal.coe_le_coe] at hs
      exact_mod_cast hs
    have h := (mul_le_mul_of_nonneg_left (le_abs_self D.v) s.2).trans
      (mul_le_mul_of_nonneg_right hs' (abs_nonneg _))
    rw [show 2*(t:ℝ)*|D.v| = 2*|D.v| * t by ring] at h
    exact h.trans (le_mul_of_one_le_right (by positivity) hz)
  have h₃ := limited_stay (y := y) (b := D.A w.1) (s := s) (k := k) (X := w.2) hw.1 hm
  unfold LocalData.loss
  rw [abs_of_nonneg (sub_nonneg.mpr (limited_le hw.1 hm))]
  unfold LocalData.gain at hg
  unfold lossBand
  linarith only [hg,h₁,h₂,h₃]

lemma loss_cover (hc : MarkedClocks α P D.N D.A) (hz : 0 ≤ z)
    (hr : 0 ≤ m) (k : Cut) :
    (P.prod μ).real {w | z < |D.loss k s y m w|} ≤
      (P.prod μ).real (D.exits k s y m) := by
  apply real_cover
  filter_upwards [good_pair hc μ] with w hw he
  by_contra h
  change z < |D.loss k s y m w| at he
  unfold LocalData.loss at he
  rw [limited_eq hw hr h,sub_self,abs_zero] at he
  exact he.not_ge hz

end TetrominoDeposition.Endgame
