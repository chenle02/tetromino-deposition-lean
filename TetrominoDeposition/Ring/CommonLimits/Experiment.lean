/-
Le Chen. A marked test experiment with both clocks on one space.
-/
module

public import TetrominoDeposition.Ring.CommonLimits.Target
public import TetrominoDeposition.Ring.ModelClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Ring.CommonLimits
open Graphical

-- Build a witness from ModelTarget. Projecting the total at one time uses no joint law across
-- observation times.
theorem witness.{u} (α : unitInterval) (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S), IsProbabilityMeasure P ∧
      ∃ (Z : S → Stream L) (N : Time → S → ℕ), IID P (letterLaw L (Cell.cellLaw α)) Z ∧
        ∀ t, Measurable (N t) ∧ IndepFun (N t) Z P ∧ HasLaw (N t) (poissonMeasure (L*t)) P := by
  obtain ⟨_, ha, A, _, hr⟩ := modelAndClocks.{u} L hL
  obtain ⟨⟨S, m, P, hp, N, B, h⟩, law⟩ := hr (Cell.cellLaw α) (ha α)
  obtain ⟨_, _, mk, _, _, hz, hi, ht⟩ := (law S P).2 N B h
  exact ⟨S, m, P, hp, _, _, hz, fun t =>
    ⟨mk.eval, hi.comp (measurable_pi_apply t) measurable_id, (ht t).1⟩⟩

end TetrominoDeposition.Ring.CommonLimits
