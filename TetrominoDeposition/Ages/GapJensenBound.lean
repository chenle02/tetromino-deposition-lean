/-
Le Chen. A small mean defect controls both signs of the difference. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapJensenPoint
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Ages.Diagram

/-- Discard the large average and then use the midpoint defect on the
remaining pairs. Both probability allowances are ε/2. -/
lemma gap_defect_probability {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsFiniteMeasure P] {x y : S → ℝ} {L ε : ℝ} (hL : 0 < L) (he : 0 < ε)
    (hi : Integrable (fun z => gapAverage (x z) (y z)) P)
    (hj : Integrable (fun z => gapDefect (x z) (y z)) P)
    (ha : (∫ z, gapAverage (x z) (y z) ∂P) ≤ L*(ε/2))
    (hd : (∫ z, gapDefect (x z) (y z) ∂P) ≤ ε^2/(8*L^3)*(ε/2)) :
    P.real {z | ε < |x z-y z|} ≤ ε := by
  let r := ε^2/(8*L^3)
  have hr : 0 < r := by unfold r; positivity
  let A := {z | L ≤ gapAverage (x z) (y z)}
  let D := {z | r ≤ gapDefect (x z) (y z)}
  have hA : P.real A ≤ ε/2 :=
    le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ => gap_average_nonneg _ _) hi L).trans ha) hL
  have hD : P.real D ≤ ε/2 :=
    le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ => gap_defect_nonneg _ _) hj r).trans hd) hr
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le A D).trans ((add_le_add hA hD).trans_eq (add_halves ε)))
  intro z hz
  rcases le_total L (gapAverage (x z) (y z)) with h | h
  · exact Or.inl h
  have hs := pow_le_pow_left₀ he.le (show ε < |x z-y z| from hz).le 2
  rw [sq_abs] at hs
  exact Or.inr ((div_le_iff₀' (by positivity : 0 < 8*L^3)).mpr
    (hs.trans (gap_defect_controls h)))

end TetrominoDeposition.Ages.Diagram
