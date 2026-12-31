/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.CenteredChild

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

lemma centered_cost (t h l d : Time) (B : ℝ) (X : FilmL ρ) :
    let U := oneEffect hc t h l d X
    ‖U-centeredChild hc t h l d B X‖^2 ≤ ‖U-trimL B U‖^2 := by
  intro U
  have he : U-centeredChild hc t h l d B X =
      U-trimL B U-projectPiece hc t (h+l+d) (U-trimL B U) := by
    unfold U
    simp only [centeredChild,proj_sub,parent_effect]
    abel
  rw [he]
  exact le_of_add_le_of_nonneg_left (proj_pythagoras hc t (h+l+d) _).le (sq_nonneg _)

lemma effect_cost (t h l d : Time) (X : FilmL ρ) :
    ‖oneEffect hc t h l d X‖^2 ≤ pieceLoss hc (t+h) l X := by
  have he := proj_contract hc t h (projectPiece hc (t+h+l) d (X-projectPiece hc (t+h) l X))
  change ‖keepOne hc t h l d (X-projectPiece hc (t+h) l X)‖^2 ≤ _ at he
  rw [keep_sub,keep_child] at he
  exact he.trans (proj_contract hc (t+h+l) d (X-projectPiece hc (t+h) l X))

lemma effect_test {Y : FilmL ρ} (hy : keepOne hc t h l d Y = Y) (X : FilmL ρ) :
    inner ℝ Y (oneEffect hc t h l d X) =
      inner ℝ Y X-inner ℝ Y (projectPiece hc (t+h) l X) := by
  rw [oneEffect,← keep_child,inner_sub_right,← keep_symm,← keep_symm,hy]

end Chord

end TetrominoDeposition.Cell
