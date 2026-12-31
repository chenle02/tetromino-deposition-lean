/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.SizeBias
public import TetrominoDeposition.Cell.BlockTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

open scoped ENNReal

omit [IsProbabilityMeasure P] in
lemma total_law (hn : Clocks P N) (z : ℤ) (t : Time) :
    P.map (fun ω => N ω z t) = poissonMeasure t := by
  have h := (hn.2.2.2.2 z 0 t bot_le).map_eq
  rw [tsub_zero] at h
  refine (Measure.map_congr ?_).trans h
  filter_upwards [hn.2.1] with ω hw
  simp [(hw z).1]

omit [IsProbabilityMeasure P] in
lemma total_mean (hn : Clocks P N) (z : ℤ) (t : Time) :
    (∫ ω, (N ω z t : ℝ) ∂P) = (t : ℝ) := by
  have m : Measurable (fun ω => N ω z t) := hn.1.eval.eval
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (measurable_of_countable (Nat.cast : ℕ → ℝ) |>.comp m).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  have e := size_shift t (fun _ => 1)
  simp only [mul_one,lintegral_const,measure_univ] at e
  have f := lintegral_map (μ := P) (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)) m
  rw [total_law hn z t,e] at f
  rw [← f,ENNReal.coe_toReal]

end TetrominoDeposition.Cell
