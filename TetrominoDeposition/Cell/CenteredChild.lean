/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SaturateScore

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

def centeredChild (hc : MarkedClocks α ρ frames flags) (t h l d : Time) (B : ℝ)
    (X : FilmL ρ) : FilmL ρ :=
  let V := trimL B (oneEffect hc t h l d X)
  V - projectPiece hc t (h+l+d) V

lemma keep_trim {X : FilmL ρ} (hx : keepOne hc t h l d X = X) (B : ℝ) :
    keepOne hc t h l d (trimL B X) = trimL B X := by
  have h₁ := keep_before hc t h l d X
  have h₂ := keep_after hc t h l d X
  rw [hx] at h₁ h₂
  rw [keepOne,fixed_comp hc h₂ (trim_ae B X),fixed_comp hc h₁ (trim_ae B X)]

lemma keep_centered (t h l d : Time) (B : ℝ) (X : FilmL ρ) :
    keepOne hc t h l d (centeredChild hc t h l d B X) =
      centeredChild hc t h l d B X := by
  simp only [centeredChild,keep_sub,keep_parent,keep_trim hc (keep_effect hc t h l d X)]

lemma centered_zero (t h l d : Time) (B : ℝ) (X : FilmL ρ) :
    projectPiece hc (t+h) l (centeredChild hc t h l d B X) = 0 := by
  have he := child_keep hc t h l d (centeredChild hc t h l d B X)
  rw [keep_centered] at he
  rw [he]
  simp only [centeredChild,proj_sub,proj_idem,sub_self]

lemma centered_small (t h l d : Time) (hb : 0 ≤ B) (X : FilmL ρ) :
    ‖centeredChild hc t h l d B X‖^2 ≤ ‖oneEffect hc t h l d X‖^2 := by
  have he := proj_pythagoras hc t (h+l+d) (trimL B (oneEffect hc t h l d X))
  exact (le_of_add_le_of_nonneg_left he.le (sq_nonneg _)).trans (trim_contract hb _)

end Chord

end TetrominoDeposition.Cell
