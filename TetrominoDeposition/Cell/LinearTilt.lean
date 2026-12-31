/-
Le Chen. The single cell on the line, score and height, reflection, and tilt. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.TrialGain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {side : EndFixed} {u v : ℝ} {z : ℤ} {t : Time}

open scoped Topology

lemma velocity_trial (h : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (u : ℝ) (ht : 0 < t) :
    Real.exp (-(t:ℝ)) * (α:ℝ) * u ≤ velocity P N (marks ∘ B) u := by
  have hi := cell_inputs h
  have he := (trial_gain h t u).trans (mean_below_speed hi .input u 0 t)
  rw [speed_common hi (cell_interacts hα)] at he
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ) from ht)
  exact le_trans (le_of_eq (by ring)) he

lemma velocity_linear (h : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (u : ℝ) :
    (α:ℝ)*u ≤ velocity P N (marks ∘ B) u := by
  let f : Time → ℝ := fun t => Real.exp (-(t:ℝ)) * (α:ℝ) * u
  have hc : Continuous f := by unfold f; fun_prop
  have hl : Tendsto f (𝓝[>] 0) (𝓝 ((α:ℝ)*u)) := by
    have he : f 0 = (α:ℝ)*u := by simp [f]
    rw [←he]
    exact hc.continuousWithinAt
  apply le_of_tendsto hl
  exact (show ∀ᶠ t : Time in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).mono
    fun _ ht => velocity_trial h hα u ht

lemma velocity_abs (h : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (u : ℝ) :
    (α:ℝ)*|u| ≤ velocity P N (marks ∘ B) u := by
  rcases le_total 0 u with h₁|h₂
  · rw [abs_of_nonneg h₁]
    exact velocity_linear h hα u
  · rw [abs_of_nonpos h₂,← cell_even h u]
    exact velocity_linear h hα (-u)

end TetrominoDeposition.Cell
