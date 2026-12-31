/-
Le Chen. The fourth moment and the two tails about the mean. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SmallSetMomentClosure
public import TetrominoDeposition.Cell.RestrictedSquare
public import TetrominoDeposition.Cell.MeanTailTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace MeanTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F B : ℝ → ℝ} {X : Ω → ℝ} {L x m b A S q ε : ℝ}

lemma choose {g : ℝ → ℝ} {h : TailParameters} {a u t d : ℝ}
    (hh : h.Valid) (hv : ConvexOn ℝ univ g) (he : ∀ x, g (-x) = g x)
    (hw : |u| < a) (ht : 1 ≤ t) (hq : 8 ≤ q) (hi : Integrable X P)
    (hu : admits P (fun ω => X ω-d) h g a u t q) :
    ∃ b, isMedian P X b := by
  have hs := smallSetMoment h hh g hv he a u t q ((abs_nonneg _).trans_lt hw)
    hw ht hq Ω P _ (hi.aemeasurable.sub aemeasurable_const) hu
  obtain ⟨b,hb⟩ := hs.1
  refine ⟨b+d,?_⟩
  simpa only [Pi.sub_apply,sub_neg_eq_add,sub_add_cancel] using shift_median hb (-d)

end MeanTail

end TetrominoDeposition.Cell
