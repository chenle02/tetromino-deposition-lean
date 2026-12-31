/-
Le Chen. The simultaneous shortfall at an arbitrary deterministic window and centre. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ShiftLow.Band
public import TetrominoDeposition.Ring.ShiftLow.Rotation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Intervals

open Graphical Lift Returns

attribute [local instance] Lift.wordSpace Lift.wordSingleton

lemma translated_band {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]
    (hm : MarkedClocks α P N M) (hL : 3 ≤ L)
    {s t : Time} (hst : s ≤ t) (z : ℤ) (W h : ℝ) :
    let G := {ω | lowBand (sliceWord L (N ω) (M ω) s t) z W h}
    MeasurableSet G ∧ P.real G =
      P.real {ω | ¬ onRing L (t-s) (exitStarts 0 W,0,0) h (N ω) (M ω)} := by
  intro G
  refine ⟨(slice_meas L hm s t) (to_countable {w | lowBand w z W h}).measurableSet,?_⟩
  let X := fun ω => rotate (z : ZMod L) (run (sliceWord L (N ω) (M ω) s t) 0)
  let Y := fun ω => run (word L (N ω) (M ω) (t-s)) 0
  have eg : G = X ⁻¹' centred L W h := Set.ext fun ω => lowBand_iff _ _ _ _
  have eh : {ω | ¬ onRing L (t-s) (exitStarts 0 W,0,0) h (N ω) (M ω)} =
      Y ⁻¹' centred L W h := Set.ext fun ω => (centred_iff hL _ _ _ _ _).symm
  rw [eg,eh]
  exact congrArg ENNReal.toReal
    ((rotated_window hm hL hst z).measure_mem_eq (centred_meas L W h))

end TetrominoDeposition.Ring.Intervals
