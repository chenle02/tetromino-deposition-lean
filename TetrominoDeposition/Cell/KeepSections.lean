/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.KeepChildAverage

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

lemma parent_effect (t h l d : Time) (X : FilmL ρ) :
    projectPiece hc t (h+l+d) (oneEffect hc t h l d X) = 0 := by
  rw [oneEffect,proj_sub,parent_keep,proj_idem,sub_self]

lemma keep_before (t h l d : Time) (X : FilmL ρ) :
    projectPiece hc t h (keepOne hc t h l d X) = keepOne hc t h l d X := by
  rw [keepOne,proj_idem]

lemma keep_after (t h l d : Time) (X : FilmL ρ) :
    projectPiece hc (t+h+l) d (keepOne hc t h l d X) = keepOne hc t h l d X := by
  rw [keepOne,← proj_comm hc (le_self_add : t+h ≤ t+h+l),proj_idem]

lemma proj_enclosed (ht : t ≤ u) (hu : u+l ≤ t+s) (X : FilmL ρ) :
    projectPiece hc u l (projectPiece hc t s X) = projectPiece hc t s X := by
  obtain ⟨h,rfl⟩ := exists_add_of_le ht
  obtain ⟨d,hd⟩ := exists_add_of_le hu
  rw [add_assoc t h l,add_assoc t (h+l) d] at hd
  rw [add_left_cancel hd,child_parent]

lemma fixed_enclosed (ht : t ≤ u) (hu : u+l ≤ t+s) {X : FilmL ρ}
    (hx : projectPiece hc t s X = X) : projectPiece hc u l X = X := by
  have he := proj_enclosed hc ht hu X
  rwa [hx] at he

end Chord

end TetrominoDeposition.Cell
