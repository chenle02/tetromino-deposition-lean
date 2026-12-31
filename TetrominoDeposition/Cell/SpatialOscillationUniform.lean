/-
Le Chen. Spatial oscillations on the integer line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SpatialOscillationRadius
public import TetrominoDeposition.Cell.SpatialOscillationOrders

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame Gaussian

namespace SpatialOscillation

universe u

lemma uniform (K : ℕ → ℝ) (q : ℝ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Profile ℝ),
      SpatialMoments P X K → ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ,
        Moment P (fun ω => oscillation n y (X ω)) q C (Real.sqrt n) := by
  let p := max 4 ⌈q⌉₊
  have hp : 4 ≤ p := le_max_left _ _
  have hq' : q ≤ p := (Nat.le_ceil q).trans
    (Nat.cast_le.mpr (show ⌈q⌉₊ ≤ p from le_max_right _ _))
  refine ⟨1 + budget K p * Real.sqrt 2 ^ p,
    add_pos zero_lt_one (mul_pos (budget_pos K p) (by positivity)), ?_⟩
  intro Ω _ P _ X h n hn y
  exact lower_order (osc_ae h _ _) (fun ω => osc_pos _ _ _) (by positivity)
    hq hq' (radius_cost h hp n hn y)

lemma from_moments (K : ℕ → ℝ) (μ : Law) [IsProbabilityMeasure μ]
    (h : SpatialMoments μ id K) : Oscillation μ := by
  intro q hq
  obtain ⟨C,hC,hb⟩ := uniform.{0} K q hq
  exact ⟨C,hC,hb _ μ id h⟩

end SpatialOscillation

end TetrominoDeposition.Cell
