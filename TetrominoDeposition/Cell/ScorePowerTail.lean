/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.TailOffMean
public import TetrominoDeposition.Cell.DeficitClosure
public import TetrominoDeposition.Cell.ConcentrationClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {v : ℝ → ℝ} {a w x y s r δ τ q C K D R : ℝ} {t : Time}

lemma score_power_tail (h : MarkedClocks α P N M) (hα : 0 < (α:ℝ))
    (ha : 0 < a) (hd : 0 < δ) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : Time), 1 ≤ (t:ℝ) → ∀ w : ℝ, |w| < a →
      ∀ (z : ℤ) (x : ℝ), 0 < x → P.real {ω | x < |scoreError P N M t w z ω|} ≤
        (C*longScale δ t/x)^q := by
  obtain ⟨b,hb,hu⟩ := scoreDeficit α hα a ha.le
  let D := gainBound α a
  let C := max (8*D^2*(q+1)) (2*b*logFactor δ)
  have hp := logFactor_pos hd
  refine ⟨C,lt_max_of_lt_right (by positivity),?_⟩
  intro t hs w hw z x hx
  obtain ⟨he,hf⟩ := (hu Ω P N M h w hw.le z t).2
  have ht := (scoreConcentration α hα a ha.le Ω P N M h w hw.le z t).2
  refine tail_shifted hq (gainBound_ge α ha.le) hs (long_one hd hs)
    (long_time hd hs) (le_max_left _ _) he ?_ ht hx
  have hg := zero_lt_one.trans_le (long_one hd hs)
  exact le_trans (b:=(2*b*logFactor δ)*longScale δ t)
    (by linarith only [hf,mul_le_mul_of_nonneg_left (bias_long hd hs) hb.le])
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hg.le)

end Chord

end TetrominoDeposition.Cell
