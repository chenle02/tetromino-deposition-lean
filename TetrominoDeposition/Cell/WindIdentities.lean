/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.WindCommute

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
  {c ν a w x y : ℝ} {r v : Time} {o p q z : ℤ} {e : Mark}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

lemma wind_identities (v : SlideList) (h : endsBy v l) (f : Film) :
    let F := windSlides v
    let G := windSlides (undoSlides v)
    let D := tape f
    G (F D) = D ∧ F (G D) = D ∧ resumeAt l (F D) = resumeAt l D ∧
    ∀ z : ℤ, F (moveRows z D) = moveRows z (F D) ∧
      G (moveRows z D) = moveRows z (G D) := by
  dsimp only
  refine ⟨?_,?_,?_,fun z => ⟨wind_move v z f,wind_move _ z f⟩⟩
  · rw [← tape_wind,← tape_wind,undo_wind]
  · rw [← tape_wind,← tape_wind,wind_undo]
  rw [← tape_wind]
  exact congrArg tape (wind_after h f)

abbrev fired (f : Film) (z : ℤ) (r : Time) (e : Mark) :=
  fires (frames f) (tape f).2 z r e

lemma fire_roll (f : Film) (z p : ℤ) (r : Time) (e : Mark) :
    fired (roll p f) (z+p) r e ↔ fired f z r e := by
  change fired f (z+p+ -p) r e ↔ _
  rw [show z+p+ -p = z by omega]

end Chord

end TetrominoDeposition.Cell
