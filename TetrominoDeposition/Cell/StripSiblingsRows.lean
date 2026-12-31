/-
Le Chen. Translations and row means respect equality on a fresh film. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsSection
public import TetrominoDeposition.Cell.StripReadbackClosure
public import TetrominoDeposition.Cell.FilmShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripSiblings

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {U V : Catalogue → ℝ}

lemma translate (hc : MarkedClocks α ρ frames flags) (W L : ℕ)
    (he : ∀ᵐ g ∂ρ, U (tape g) = V (tape g)) :
    ∀ᵐ g ∂ρ, stripAverage W L U (tape g) = stripAverage W L V (tape g) := by
  have h : ∀ᵐ g ∂ρ, ∀ j : ℤ, U (tape (roll j g)) = V (tape (roll j g)) :=
    ae_all_iff.mpr fun j => (roll_mp hc j).quasiMeasurePreserving.ae he
  filter_upwards [h] with g hg
  unfold stripAverage
  congr 1
  exact Finset.sum_congr rfl fun j _ => hg (-(j*(W:ℤ)))

lemma means (hc : MarkedClocks α ρ frames flags)
    (hu : Measurable U) (hv : Measurable V)
    (he : ∀ᵐ g ∂ρ, U (tape g) = V (tape g)) (S : Set ℤ) :
    ∀ᵐ g ∂ρ, rowMean (ρ.map tape) S U (tape g) = rowMean (ρ.map tape) S V (tape g) := by
  have ht : MeasurePreserving tape ρ (ρ.map tape) := ⟨tape_meas,rfl⟩
  have h := (StripReplacement.splice_mp hc S).quasiMeasurePreserving.ae he
  filter_upwards [Measure.ae_ae_of_ae_prod h] with g hg
  rw [StripReadback.row_pull ht S hu,StripReadback.row_pull ht S hv]
  exact integral_congr_ae hg

lemma diff_eq (hc : MarkedClocks α ρ frames flags) (W L : ℕ) (i : ℤ)
    (hu : Measurable U) (hv : Measurable V)
    (he : ∀ᵐ g ∂ρ, U (tape g) = V (tape g)) :
    ∀ᵐ g ∂ρ, stripDiff (ρ.map tape) W (stripAverage W L U) i (tape g) =
      stripDiff (ρ.map tape) W (stripAverage W L V) i (tape g) := by
  have h := means hc (stripAverage_meas W L hu) (stripAverage_meas W L hv)
    (translate hc W L he)
  filter_upwards [h (throughStrip W i), h (throughStrip W (i-1))] with g h₁ h₂
  exact congrArg₂ (· - ·) h₁ h₂

end StripSiblings

end TetrominoDeposition.Cell
