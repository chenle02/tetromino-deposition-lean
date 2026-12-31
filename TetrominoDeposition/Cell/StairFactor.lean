/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.StairEvents

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

lemma later_mass (h : MarkedClocks α P N B) (z : ℤ) (hrt : r ≤ t) :
    P (stickyLater N B z r t) = poissonMeasure (fraction α * (t-r)) (Ioi 0) := by
  let V := fun ω => clocksOf N B ω (z,true) t - clocksOf N B ω (z,true) r
  have hl : HasLaw V (poissonMeasure (fraction α * (t-r))) P :=
    stream_law h z true hrt
  rw [← hl.map_eq,Measure.map_apply_of_aemeasurable hl.aemeasurable measurableSet_Ioi]
  congr 1
  ext ω
  simp [V,stickyLater]

lemma stair_factor (h : MarkedClocks α P N B) (s : Time) (k : ℕ) (f : ℕ → ℤ)
    (z : ℤ) {a : Time} (har : a ≤ r) (hrt : r ≤ t) :
    P (orderEvent N B s k f a ∩ stickyLater N B z r t) =
      P (orderEvent N B s k f a) * poissonMeasure (fraction α * (t-r)) (Ioi 0) := by
  let X := clocksOf N B
  let c := fun _ : Tag => r
  let A := {x | stair x s k f a}
  let D := {x : ClockField | 0 < x (z,true) (t-r)}
  have hd : MeasurableSet D := measurableSet_lt measurable_const
    ((measurable_pi_apply _).comp (measurable_pi_apply _))
  have eq₁ : orderEvent N B s k f a = (through c ∘ X) ⁻¹' A :=
    Set.ext fun _ => (stair_through _ _ _ _ har).symm
  have eq₂ : stickyLater N B z r t = (restart c ∘ X) ⁻¹' D := by
    ext ω
    simp [stickyLater,X,D,c,restart,add_tsub_cancel_of_le hrt]
  rw [← later_mass h z hrt,eq₁,eq₂]
  exact ((freshRegions α Ω P N B h).2.2 c).2.2.1.measure_inter_preimage_eq_mul
    A D (stair_meas _ _ _ _) hd

end TetrominoDeposition.Cell
