/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.TrialUnion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

def trialTime (q : ℚ) := (q:ℝ).toNNReal

abbrev TrialCut (s t : Time) := {q : ℚ // trialTime q ∈ Ioo s t}

lemma trialTime_mono : Monotone trialTime := by
  intro i j h
  exact Real.toNNReal_mono (by exact_mod_cast h)

lemma trialTime_between (h : s < t) : ∃ q, trialTime q ∈ Ioo s t := by
  obtain ⟨q,hq,hr⟩ := exists_rat_btwn (show (s:ℝ) < t from h)
  have hp := s.coe_nonneg.trans hq.le
  have he : (trialTime q:ℝ) = q := Real.coe_toNNReal _ hp
  exact ⟨q,show (s:ℝ) < trialTime q by rwa [he], show (trialTime q:ℝ) < t by rwa [he]⟩

/-- Test for a strictly time-ordered list of sticky arrivals, reading
from the output. A rational cut separates the first from the rest. -/
def stair (x : ClockField) (s : Time) : ℕ → (ℕ → ℤ) → Time → Prop
  | 0, _, _ => True
  | k+1, f, t => ∃ q : TrialCut s t,
      stair x s k (f ∘ Nat.succ) (trialTime q) ∧
        x (f 0,true) (trialTime q) < x (f 0,true) t

lemma stair_mono {x : ClockField} (hx : ∀ j, Monotone (x (j,true)))
    (s : Time) (k : ℕ) (f : ℕ → ℤ) : Monotone (stair x s k f) := by
  intro r t h
  cases k with
  | zero => simp [stair]
  | succ k =>
    simp only [stair]
    rintro ⟨q,he,hg⟩
    exact ⟨⟨q,q.property.1,q.property.2.trans_le h⟩,he,hg.trans_le (hx _ h)⟩

end TetrominoDeposition.Cell
