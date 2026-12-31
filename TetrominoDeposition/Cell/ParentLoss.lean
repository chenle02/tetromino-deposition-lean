/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ProjectionEnergy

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

lemma proj_adjacent_rev (t s d : Time) (X : FilmL ρ) :
    projectPiece hc (t+s) d (projectPiece hc t s X) = projectPiece hc t (s+d) X := by
  rw [← proj_comm hc (le_refl (t+s)),proj_adjacent]

lemma loss_split (t s d : Time) (X : FilmL ρ) :
    pieceLoss hc t (s+d) X =
      pieceLoss hc t s X + pieceLoss hc (t+s) d (projectPiece hc t s X) := by
  have hx := proj_pythagoras hc (t+s) d (projectPiece hc t s X)
  rw [proj_adjacent_rev] at hx
  linarith only [hx,proj_pythagoras hc t s X,proj_pythagoras hc t (s+d) X]

lemma loss_orthogonal (ht : t+s ≤ u) (d : Time) (X : FilmL ρ) :
    pieceLoss hc u d X =
      pieceLoss hc u d (X-projectPiece hc t s X) +
      pieceLoss hc u d (projectPiece hc t s X) := by
  have h := proj_pythagoras hc t s (projectPiece hc u d X)
  unfold pieceLoss at h
  rw [proj_comm hc ht] at h
  have h₁ := proj_pythagoras hc u d (X-projectPiece hc t s X)
  rw [proj_sub] at h₁
  have h₂ := proj_pythagoras hc t s X
  unfold pieceLoss at h₂
  linarith only [h,h₁,h₂,proj_pythagoras hc u d X,
    proj_pythagoras hc u d (projectPiece hc t s X)]

lemma loss_monotone (ht : t+s ≤ u) (d : Time) (X : FilmL ρ) :
    pieceLoss hc u d (projectPiece hc t s X) ≤ pieceLoss hc u d X := by
  rw [loss_orthogonal hc ht d X]
  exact le_add_of_nonneg_left (sq_nonneg _)

end Chord

end TetrominoDeposition.Cell
