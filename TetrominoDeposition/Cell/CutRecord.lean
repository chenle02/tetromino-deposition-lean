/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.ChargeSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

def pastRecord (a : Time) (r : Scored) : Scored :=
  (stopped r.1.1 r.1.2 a, beforeScores a r.2)

def nextRecord (a : Time) (r : Scored) : Scored :=
  (resumeAt a r.1,laterScores a r.2)

def endRecord (side : EndFixed) (T : ℕ) (t : Time) : Scored → Scored :=
  match side with
  | .output => nextRecord t
  | .input => pastRecord T

def restRecord (side : EndFixed) (T : ℕ) (t : Time) : Scored → Scored :=
  match side with
  | .output => pastRecord t
  | .input => nextRecord T

lemma past_score (X : ScoreField) (t : Time) (side : EndFixed) (u : ℝ) (z : ℤ) :
    beforeScores t X z (initialWindow t) side u = X z (initialWindow t) side u := by
  simp [beforeScores,historyField,earlierScores,initialWindow]

lemma past_max (r : Scored) (side : EndFixed) (u θ : ℝ)
    (b T : ℕ) (t : Time) (i : ℤ) :
    intervalExp side u θ b T t i (pastRecord t r).2 =
      intervalExp side u θ b T t i r.2 := by
  simp only [intervalExp,intervalMax,pastRecord,past_score]

lemma past_charge {r : Scored} (h : regular r.1.1) (side : EndFixed) (u θ : ℝ)
    (b T : ℕ) (i : ℤ) :
    charge side u θ b T i (pastRecord T r) = charge side u θ b T i r := by
  unfold charge
  rw [past_max]
  have he : (pastRecord T r).1 ∈ reached side b T i ↔ r.1 ∈ reached side b T i :=
    reached_past h r.1.2 side b T i
  by_cases hi : r.1 ∈ reached side b T i <;> simp [he,hi]

end TetrominoDeposition.Cell
