/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.KeepWindow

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

def pieceLoss (hc : MarkedClocks α ρ frames flags) (t s : Time) (X : FilmL ρ) :=
  ‖X-projectPiece hc t s X‖^2

lemma proj_perp (t s : Time) (X Y : FilmL ρ) :
    inner ℝ (X-projectPiece hc t s X) (projectPiece hc t s Y) = 0 := by
  rw [inner_sub_left,proj_symmetric,proj_idem,sub_self]

lemma proj_pythagoras (t s : Time) (X : FilmL ρ) :
    pieceLoss hc t s X + ‖projectPiece hc t s X‖^2 = ‖X‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (proj_perp hc t s X X)
  rw [sub_add_cancel] at h
  simpa only [pieceLoss,sq] using h.symm

lemma proj_contract (t s : Time) (X : FilmL ρ) :
    ‖projectPiece hc t s X‖^2 ≤ ‖X‖^2 := by
  rw [← proj_pythagoras hc t s X]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma proj_self (t s : Time) (X : FilmL ρ) :
    inner ℝ X (projectPiece hc t s X) = ‖projectPiece hc t s X‖^2 := by
  rw [← real_inner_self_eq_norm_sq,proj_symmetric,proj_idem]

lemma loss_empty (t : Time) (X : FilmL ρ) : pieceLoss hc t 0 X = 0 := by
  simp [pieceLoss,proj_origin]

end Chord

end TetrominoDeposition.Cell
