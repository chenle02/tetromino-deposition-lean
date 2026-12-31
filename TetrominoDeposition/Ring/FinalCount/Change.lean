/-
Le Chen. Restore a fixed count after a deterministic cut.
-/
module

public import TetrominoDeposition.Ring.FinalCount.Target
public import TetrominoDeposition.Ring.CostClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace TetrominoDeposition.Ring.FinalCount

open Graphical

variable {S : Type u} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
  {L : ℕ} [NeZero L] {α : unitInterval} {Z : S → Stream L}

omit [IsProbabilityMeasure Q] in
lemma restore {L : ℕ} {H V : S → Surface L} (x y : ZMod L)
    (ih : Integrable (fun ω => |H ω x - H ω y|) Q)
    (iv : Integrable (fun ω => |V ω x - V ω y|) Q)
    {e : ℝ} (hc : ∀ z, let E := fun ω => |H ω z - V ω z|
      Integrable E Q ∧ (∫ ω, E ω ∂Q) ≤ e) :
    (∫ ω, |V ω x - V ω y| ∂Q) ≤ (∫ ω, |H ω x - H ω y| ∂Q) + 2*e := by
  have hh := (hc x).1.add (hc y).1
  have ht := integral_mono iv (ih.add hh) fun ω => by
    change |V ω x - V ω y| ≤ |H ω x - H ω y| + (|H ω x - V ω x| + |H ω y - V ω y|)
    rw [show V ω x - V ω y = H ω x - H ω y -
      ((H ω x - V ω x) - (H ω y - V ω y)) by ring]
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))
  rw [integral_add' ih hh, integral_add' (hc x).1 (hc y).1] at ht
  rw [two_mul]
  exact ht.trans (add_le_add le_rfl (add_le_add (hc x).2 (hc y).2))

/-- The one constant works for all cuts and all columns. -/
def Charges.{v} (D : ℝ) : Prop :=
  ∀ (α : unitInterval) (L : ℕ) [NeZero L], 3 ≤ L →
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → Stream L), IID P (letterLaw L (Cell.cellLaw α)) U →
  ∀ (j m : ℕ) (J : Ω → ℕ), Measurable J → HasLaw J (poissonMeasure m) P →
    IndepFun J U P → ∀ z : ZMod L,
      let E := fun ω => |height (U ω) (j+m) z - height (U ω) (j+J ω) z|
      Integrable E P ∧ (∫ ω, E ω ∂P) ≤ D * Real.sqrt (((m:ℝ)/L)/L)

lemma charges.{v} : ∃ D : ℝ, 0 < D ∧ Charges.{v} D := by
  obtain ⟨D, hd, hc⟩ := wordCost.{v}
  refine ⟨D, hd, ?_⟩
  intro α L _ hl Ω _ P _ U hu j m J hm hj hi z
  exact (hc α L hl Ω P U hu (fun H => H z) (.inr ⟨z,rfl⟩)).2.1 j m J hm hj hi

omit [IsProbabilityMeasure Q] in
lemma gap_integrable (hz : IID Q (letterLaw L (Cell.cellLaw α)) Z) (n : ℕ) (x y : ZMod L) :
    Integrable (fun ξ => |height (Z ξ) n x - height (Z ξ) n y|) Q :=
  prefix_integrable hz n (fun h => |h x - h y|)

end TetrominoDeposition.Ring.FinalCount
