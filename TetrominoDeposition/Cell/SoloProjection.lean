/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ParentLoss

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

def keepOne (hc : MarkedClocks α ρ frames flags) (t h l d : Time) (X : FilmL ρ) :=
  projectPiece hc t h (projectPiece hc (t+h+l) d X)

def oneEffect (hc : MarkedClocks α ρ frames flags) (t h l d : Time) (X : FilmL ρ) :=
  keepOne hc t h l d X - projectPiece hc t (h+l+d) X

lemma keep_symm (t h l d : Time) (X Y : FilmL ρ) :
    inner ℝ (keepOne hc t h l d X) Y = inner ℝ X (keepOne hc t h l d Y) := by
  unfold keepOne
  rw [proj_symmetric,proj_symmetric,proj_comm hc (le_self_add : t+h ≤ t+h+l)]

lemma keep_twice (t h l d : Time) (X : FilmL ρ) :
    keepOne hc t h l d (keepOne hc t h l d X) = keepOne hc t h l d X := by
  unfold keepOne
  rw [← proj_comm hc (le_self_add : t+h ≤ t+h+l) d (projectPiece hc (t+h+l) d X),
    proj_idem,proj_idem]

lemma keep_parent (t h l d : Time) (X : FilmL ρ) :
    keepOne hc t h l d (projectPiece hc t (h+l+d) X) = projectPiece hc t (h+l+d) X := by
  have h₁ : projectPiece hc (t+h+l) d (projectPiece hc t (h+l+d) X) =
      projectPiece hc t (h+l+d) X := by
    rw [add_assoc t h l,← proj_adjacent_rev hc t (h+l) d,proj_idem]
  unfold keepOne
  rw [h₁,add_assoc h l d,← proj_adjacent hc t h (l+d),proj_idem]

end Chord

end TetrominoDeposition.Cell
