/-
Le Chen. Uniform first moment of the score deficit via the flat search. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TailMoment
public import TetrominoDeposition.Ages.ClockInput
public import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {a c C γ M u r : ℝ}

def shortfallScale (a C M : ℝ) : ℝ := |M| + a + (1+a)*(C+1)

def shortfallConstant (a c C M : ℝ) : ℝ :=
  tailMomentConstant c C * shortfallScale a C M

lemma shortfallScale_pos (ha : 0 ≤ a) (hC : 0 < C) (M : ℝ) :
    0 < shortfallScale a C M := by
  unfold shortfallScale
  positivity

lemma shortfallConstant_pos (ha : 0 ≤ a) (hC : 0 < C) (c M : ℝ) :
    0 < shortfallConstant a c C M :=
  mul_pos (tailMomentConstant_pos c C) (shortfallScale_pos ha hC M)

/-- Tilt a winning flat path. If its start and score are both small,
then the tilted score is large enough to rule out a large deficit. -/
lemma shortfall_search_tail (hk : X.KernelInput) (hs : X.ScoreBounds a c C)
    (hv : X.SpeedInput a γ M) (hc : 0 < c) (hC : 0 < C)
    (hu : |u| ≤ a) (hr : 0 ≤ r) (z : ℝ) (hz : 1 ≤ z) :
    X.law.real {ω | z * (shortfallScale a C M * (1+r)) < X.shortfall u r ω} ≤
      C * Real.exp (-c*z) := by
  have ha := (abs_nonneg u).trans hu
  have hz₀ := zero_le_one.trans hz
  have hr₁ := add_nonneg zero_le_one hr
  let t := (C+1)*(z*(1+r))
  have hzr : 1+r ≤ z*(1+r) := le_mul_of_one_le_left hr₁ hz
  have hzr' : z ≤ z*(1+r) := le_mul_of_one_le_right hz₀ (le_add_of_nonneg_right hr)
  have ht : z ≤ t := hzr'.trans (le_mul_of_one_le_left (mul_nonneg hz₀ hr₁)
    (le_add_of_nonneg_left hC.le))
  have ht' : C*(1+r) ≤ t := mul_le_mul (le_add_of_nonneg_right zero_le_one)
    hzr hr₁ (add_nonneg hC.le zero_le_one)
  have hv' : X.speed u ≤ |M|+a := by
    have h := (abs_le.mp (hv.2.2.2.1 u 0)).2
    rw [sub_zero] at h
    linarith only [h, hv.2.2.2.2.1, le_abs_self M, hu]
  have hv'' : r*X.speed u ≤ (|M|+a)*(z*(1+r)) := by
    rw [mul_comm r]
    exact mul_le_mul hv' ((le_add_of_nonneg_left zero_le_one).trans hzr) hr
      (add_nonneg (abs_nonneg M) ha)
  have hzB : 0 ≤ z * (shortfallScale a C M * (1+r)) :=
    mul_nonneg hz₀ (mul_nonneg (shortfallScale_pos ha hC M).le hr₁)
  refine le_trans ?_ ((hs.2 r hr t ht').trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hc.le))) hC.le))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hk.1] with ω hw
  intro hh
  obtain ⟨x,hx⟩ := score_winner (X := X) hw.1 hw.2 0 r 0 0
  refine ⟨x,_,hx,?_⟩
  by_contra he
  simp only [not_or, not_lt] at he
  have hq := (hx.tilt u).le_score hw.1 hw.2
  rw [sub_zero, Int.cast_zero, sub_zero] at hq
  have ham : |u*(x:ℝ)| ≤ a*t := by
    rw [abs_mul]
    exact mul_le_mul hu he.1 (abs_nonneg _) ha
  change z*(shortfallScale a C M * (1+r)) < max (r*X.speed u - X.score 0 r u 0 ω) 0 at hh
  apply hh.not_ge
  refine max_le ?_ hzB
  have hid : z*(shortfallScale a C M * (1+r)) = (|M|+a)*(z*(1+r)) + t + a*t := by
    unfold shortfallScale t
    ring
  linarith only [hv'', hq, (abs_le.mp ham).1, (abs_le.mp he.2).1, hid]

lemma shortfall_moment (hk : X.KernelInput) (hs : X.ScoreBounds a c C)
    (hv : X.SpeedInput a γ M) (hc : 0 < c) (hC : 0 < C)
    (hu : |u| ≤ a) (hr : 0 ≤ r) :
    Integrable (X.shortfall u r) X.law ∧
      (∫ ω, X.shortfall u r ω ∂X.law) ≤ shortfallConstant a c C M * (1+r) := by
  have hi := ((hs.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 r hr).1
  have hf : Integrable (X.shortfall u r) X.law :=
    ((integrable_const _).sub hi).sup (integrable_const _)
  have hB := mul_pos (shortfallScale_pos ((abs_nonneg u).trans hu) hC M)
    (add_pos_of_pos_of_nonneg one_pos hr)
  have hm := tail_moments hf.aemeasurable (Eventually.of_forall fun _ => le_max_right _ _)
    hc hB (shortfall_search_tail hk hs hv hc hC hu hr)
  exact ⟨hf, hm.2.2.1.trans_eq (mul_assoc _ _ _).symm⟩

end TetrominoDeposition.Ages.Diagram
