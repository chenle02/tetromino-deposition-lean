/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.DepthEnvelope

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

def intervalPrice (δ z : ℝ) := 3 + 4/δ*z

lemma intervalPrice_pos {δ z : ℝ} (hδ : 0 < δ) (hz : 0 ≤ z) :
    0 < intervalPrice δ z := by unfold intervalPrice; positivity

lemma intervalPrice_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (intervalPrice δ) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity)) _

lemma radius_price {b T : ℕ} {δ : ℝ} (hδ : 0 < δ) (ht : 0 < T)
    (hb : δ*T/2 ≤ (b : ℝ)) (n : Counts) (side : EndFixed) :
    2 * (blockRadius n side b T : ℝ) + 1 ≤ intervalPrice δ (peakRatio n side b T) := by
  let d := peakDepth n side b T
  let k := 4 * d / b
  have h : (k : ℝ)*b ≤ 4*d := by exact_mod_cast Nat.div_mul_le_self (4*d) b
  have hh := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)).trans h
  change 2 * ((1+k : ℕ) : ℝ) + 1 ≤ 3 + 4/δ * (4 * (d : ℝ) / T)
  push_cast
  field_simp
  linarith

end TetrominoDeposition.Cell
