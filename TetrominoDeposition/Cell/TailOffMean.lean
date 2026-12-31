/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.PowerTailCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {v : ℝ → ℝ} {a w x y s r δ τ q C K D R : ℝ} {t : Time}

lemma tail_shifted {X : Ω → ℝ} {m b : ℝ}
    (hq : 0 < q) (hD : 1 ≤ D)
    (hs : 1 ≤ s) (hR : 1 ≤ R) (hR' : s ≤ R^2)
    (hC : 8*D^2*(q+1) ≤ C) (hb : 0 ≤ b-m) (hc : 2*(b-m) ≤ C*R)
    (ht : ∀ r : ℝ, 0 ≤ r → P.real {ω | r ≤ |X ω - m|} ≤
      2 * Real.exp (-(min (r^2 / (1+s)) r) / (4*D^2))) (hx : 0 < x) :
    P.real {ω | x < |X ω - b|} ≤ (C*R/x)^q := by
  by_cases hz : x ≤ C*R
  · exact ((measureReal_mono (subset_univ _)).trans_eq probReal_univ).trans
      (Real.one_le_rpow ((one_le_div hx).mpr hz) hq.le)
  have hsub : {ω | x < |X ω - b|} ⊆ {ω | x/2 ≤ |X ω - m|} := by
    intro ω hω
    change x < |X ω - b| at hω
    change x/2 ≤ |X ω - m|
    have he := abs_sub_le (X ω) m b
    rw [abs_sub_comm m b,abs_of_nonneg hb] at he
    linarith
  exact ((measureReal_mono hsub).trans (ht _ (by positivity))).trans
    (exp_tail_power hq hD hs hR hR' hC (lt_of_not_ge hz))

end Chord

end TetrominoDeposition.Cell
