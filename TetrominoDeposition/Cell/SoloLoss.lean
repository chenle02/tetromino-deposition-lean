/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SoloProjection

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

lemma oneEffect_pair (t h l d : Time) (X : FilmL ρ) :
    ‖oneEffect hc t h l d X‖^2 = inner ℝ X (oneEffect hc t h l d X) := by
  let Y := projectPiece hc t (h+l+d) X
  let U := keepOne hc t h l d X
  have h₁ : inner ℝ U U = inner ℝ X U := by
    unfold U
    rw [keep_symm,keep_twice]
  have h₂ : inner ℝ U Y = inner ℝ X Y := by
    unfold U Y
    rw [keep_symm,keep_parent]
  have h₃ : inner ℝ Y Y = inner ℝ X Y := by
    unfold Y
    rw [proj_symmetric,proj_idem]
  change ‖U-Y‖^2 = inner ℝ X (U-Y)
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    inner_sub_right,real_inner_comm U Y,h₁,h₂,h₃]
  ring

lemma oneEffect_front (t l d : Time) (X : FilmL ρ) :
    oneEffect hc t 0 l d X = projectPiece hc (t+l) d (X-projectPiece hc t l X) := by
  rw [oneEffect,keepOne,zero_add,add_zero,proj_origin,proj_sub,proj_adjacent_rev]

lemma front_loss (t l d : Time) (X : FilmL ρ) :
    pieceLoss hc (t+l) d (X-projectPiece hc t l X)+‖oneEffect hc t 0 l d X‖^2 =
      pieceLoss hc t l X := by
  rw [oneEffect_front]
  exact proj_pythagoras hc (t+l) d _

end Chord

end TetrominoDeposition.Cell
