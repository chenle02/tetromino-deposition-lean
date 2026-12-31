/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ClipTranslationsTarget
public import TetrominoDeposition.Cell.ChildCountClosure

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
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable (hc : MarkedClocks α ρ frames flags)

lemma keep_sub (t h l d : Time) (X Y : FilmL ρ) :
    keepOne hc t h l d (X-Y) = keepOne hc t h l d X-keepOne hc t h l d Y := by
  simp only [keepOne,proj_sub]

lemma keep_child (t h l d : Time) (X : FilmL ρ) :
    keepOne hc t h l d (projectPiece hc (t+h) l X) =
      projectPiece hc t (h+l+d) X := by
  rw [keepOne,proj_adjacent_rev,proj_adjacent,add_assoc h l d]

lemma child_keep (t h l d : Time) (X : FilmL ρ) :
    projectPiece hc (t+h) l (keepOne hc t h l d X) =
      projectPiece hc t (h+l+d) X := by
  rw [keepOne,proj_adjacent_rev,add_assoc t h l,proj_adjacent]

lemma keep_effect (t h l d : Time) (X : FilmL ρ) :
    keepOne hc t h l d (oneEffect hc t h l d X) = oneEffect hc t h l d X := by
  rw [oneEffect,keep_sub,keep_twice,keep_parent]

lemma child_parent (t h l d : Time) (X : FilmL ρ) :
    projectPiece hc (t+h) l (projectPiece hc t (h+l+d) X) =
      projectPiece hc t (h+l+d) X := by
  have he := child_keep hc t h l d (projectPiece hc t (h+l+d) X)
  rwa [keep_parent,proj_idem] at he

lemma parent_keep (t h l d : Time) (X : FilmL ρ) :
    projectPiece hc t (h+l+d) (keepOne hc t h l d X) =
      projectPiece hc t (h+l+d) X := by
  have he := child_keep hc t h l d (keepOne hc t h l d X)
  rw [keep_twice,child_keep] at he
  exact he.symm

end Chord

end TetrominoDeposition.Cell
