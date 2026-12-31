/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.ForwardCount
public import TetrominoDeposition.Cell.GridMargin

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}
variable [IsProbabilityMeasure P] {s t : Time} {J C : Finset ℤ} {z : ℤ}

theorem ahead_bound (h : Clocks P N) (hst : s ≤ t) (J C : Finset ℤ) (k : ℕ) (x : ℤ) :
    let E := {ω | ahead (N ω) t J C k x s}
    NullMeasurableSet E P ∧ P.real E ≤ (J.card * C.card * ((t : ℝ) - s))^k / k.factorial := by
  refine limit_bound _ (fun m => forwardGrid N s (mesh s t m) J C m k x m) _
    (fun _ => forwardGrid_meas h _ _ _ _ _ _ _ _) (fun m hm => ?_)
    ((regular_ae h).mono fun _ hn => ahead_iff_grids hn hst)
  have bound := forward_bound h s (mesh s t m) J C k x m
  rw [mesh, NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'),
    NNReal.coe_sub hst] at bound
  exact bound

theorem seek_bound (h : Clocks P N) (side : EndFixed) (hst : s ≤ t)
    (J C : Finset ℤ) (z : ℤ) (k : ℕ) :
    let E := {ω | seek side (N ω) J C s t z k}
    NullMeasurableSet E P ∧ P.real E ≤ (J.card * C.card * ((t : ℝ) - s))^k / k.factorial := by
  cases side with
  | input => exact ahead_bound h hst J C k z
  | output => exact series_bound h hst J C k z

end TetrominoDeposition.Cell
