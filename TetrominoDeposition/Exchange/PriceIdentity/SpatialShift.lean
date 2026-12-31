/-
Le Chen. Spatial translation of lineScore and sMax and law invariance of
spatially shifted marked clocks.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.LawBridge
public import TetrominoDeposition.Exchange.PriceIdentity.ScoreBridge
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

lemma marks_bitShift_eq (b : Bits) (d : ℤ) :
    marks (b ∘ bitShift d) = shiftMarks d (marks b) := rfl

lemma lineScore_shift_eq {n : Counts} {b : Bits} {hor : Time} {d : ℤ}
    (hn : good n) (he : exactDepth n) (hsn : good (shift d n))
    (hse : exactDepth (shift d n)) {z : ℤ} :
    lineScore (shift d n) (shiftMarks d (marks b)) z (initialWindow hor) .output 0 =
      lineScore n (marks b) (z + d) (initialWindow hor) .output 0 := by
  have he1 := scores_shift hn he (marks b) d
  rw [scores_eq hsn hse (shiftMarks d (marks b))] at he1
  have hcon := congrArg (fun f : ScoreField => (f z (initialWindow hor) .output 0).1) he1
  simpa only [scores, Graphical.shift] using hcon

lemma sMax_shift_eq {n : Counts} {b : Bits} {hor : Time} {d : ℤ}
    (hn : good n) (he : exactDepth n) (hsn : good (shift d n))
    (hse : exactDepth (shift d n)) (y : ℤ) :
    PriceSample.sMax (shift d n) (b ∘ bitShift d) hor y =
      PriceSample.sMax n b hor (y + d) := by
  rw [sMax_eq_lineScore_coe hsn, sMax_eq_lineScore_coe hn]
  have hm : marks (b ∘ bitShift d) = shiftMarks d (marks b) := rfl
  rw [hm]
  congr 1
  exact lineScore_shift_eq hn he hsn hse

lemma integral_pair_shift_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    (hMC : MarkedClocks α P N B) (d : ℤ) (F : Counts × Bits → ℝ) (hF : Measurable F) :
    (∫ ω, F (N ω, B ω) ∂P) =
      ∫ ω, F (shift d (N ω), B ω ∘ bitShift d) ∂P := by
  have hID := Cell.input_law hMC (Cell.shifted_inputs hMC d)
  simpa only [Function.comp_apply] using (hID.comp hF).integral_eq

end TetrominoDeposition.Exchange.PriceIdentity
