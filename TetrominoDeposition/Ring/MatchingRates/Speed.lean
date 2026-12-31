/-
Le Chen. Uniform speed bounds from the cost of one launch. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.MatchingRates.Target
import TetrominoDeposition.Ring.CostClosure
import TetrominoDeposition.Ring.UnitSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.MatchingRates

open Graphical

/-- The first increment gives the lower bound. Summing the upper
increments rules out a finite witness above A/L. -/
lemma speed.{u} :
    ∃ A : ℝ, 0 < A ∧
      ∀ (α : unitInterval) (L : ℕ) [NeZero L], 3 ≤ L →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Stream L), IID P (letterLaw L (Cell.cellLaw α)) Z →
        let γ := launchSpeed L (Cell.cellLaw α)
        1 ≤ (L:ℝ) * γ ∧ (L:ℝ) * γ ≤ A := by
  obtain ⟨A, hA, cost⟩ := wordCost.{u}
  refine ⟨A, hA, ?_⟩
  intro α L _ hL Ω _ P _ Z hz γ
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  let f := fun n => ∫ ω, height (Z ω) n 0 ∂P
  have h0 : f 0 = 0 := by simp [f, height, run]
  have hf : ∀ j, 1 / (L:ℝ) ≤ f (j+1) - f j ∧ f (j+1) - f j ≤ A / (L:ℝ) :=
    fun j => ((cost α L hL Ω P Z hz (fun H => H 0) (.inr ⟨0, rfl⟩)).1 j).2
  obtain ⟨_, upper, witness⟩ := unit_speed (cell_admissible hL α) hz
  rw [mul_comm (L:ℝ), ← div_le_iff₀ hl, ← le_div_iff₀ hl]
  constructor
  · have h1 := (hf 0).1
    rw [h0, sub_zero] at h1
    exact h1.trans (by simpa only [Nat.cast_one, mul_one] using upper 1 0)
  · apply le_of_not_gt
    intro h
    obtain ⟨n, _, hn⟩ := witness _ h 0
    have hu := (step_dist hf n 0).2
    rw [h0, sub_zero, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at hu
    exact hn.not_ge ((le_abs_self _).trans hu)

end TetrominoDeposition.Ring.MatchingRates
