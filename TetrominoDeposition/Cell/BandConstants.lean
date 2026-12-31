/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.SpatialLogTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {T : Time} {u b c d r x K L J C : ℝ} {m n j : ℕ} {y : ℤ}

def bandCutoff (K : ℝ) := 1 / (K*(1+2*K)^2)

lemma enough_time {t : ℝ} (ht : 0 < t) (hC : 0 < C) (hK : K = 8*(C+1))
    (hL : 0 ≤ L) (hj : (j:ℝ)*(1+L)^2 ≤ bandCutoff K*t) :
    C * (1/K + (j:ℝ)*(1+2*K*(1+L))^2/t) ≤ 1/4 := by
  have hp : 0 < K := by linarith
  have hm : (j:ℝ)*(1+2*K*(1+L))^2/t ≤ 1/K := by
    rw [div_le_iff₀ ht]
    calc
      _ ≤ (j:ℝ)*((1+2*K)*(1+L))^2 := by
        gcongr
        linarith
      _ = (j:ℝ)*(1+L)^2*(1+2*K)^2 := by ring
      _ ≤ bandCutoff K*t*(1+2*K)^2 := by gcongr
      _ = _ := by unfold bandCutoff; field_simp
  have hh : C * (1/K + 1/K) ≤ 1/4 := by
    field_simp
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hm _) hC.le) hh

end Competition

end TetrominoDeposition.Cell
