/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SplitFine

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

variable (hc : MarkedClocks α ρ frames flags)

lemma count_fine (t l : Time) (n : ℕ) (X : FilmL ρ) :
    pieceLoss hc t ((n:Time)*l) X ≤ fineLoss hc t l n X := by
  induction n generalizing t X with
  | zero => simp [loss_empty,fineLoss]
  | succ n ih =>
    rw [time_step,loss_split,fine_next,add_comm (pieceLoss _ _ _ _)]
    exact add_le_add_left ((ih (t+l) _).trans (fine_below hc t l n X)) _

lemma count_solo (t l : Time) (n : ℕ) (X : FilmL ρ) :
    2*pieceLoss hc t ((n:Time)*l) X ≤ fineLoss hc t l n X+soloLoss hc t l n X := by
  induction n generalizing t X with
  | zero => simp [loss_empty,fineLoss,soloLoss]
  | succ n ih =>
    rw [time_step,loss_split,fine_next,solo_next]
    have ht := ih (t+l) (projectPiece hc t l X)
    have hf := count_fine hc (t+l) l n (X-projectPiece hc t l X)
    linarith only [ht,hf,fine_orthogonal hc t l n X,front_loss hc t l ((n:Time)*l) X]

end Chord

end TetrominoDeposition.Cell
