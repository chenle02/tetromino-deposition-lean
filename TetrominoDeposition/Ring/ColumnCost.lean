/-
Le Chen. One universal bound, for every column and the spatial mean. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.AgeMean
public import TetrominoDeposition.Ring.DepthCost
public import TetrominoDeposition.Ring.IncrementCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {α : unitInterval} {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Stream L}

def costBound := 1 + 8*(96*Real.exp 1)

lemma cost_steps (hL : 3 ≤ L) (h : IID P (letterLaw L (Cell.cellLaw α)) Z)
    (n : ℕ) :
    let f := expectedHeight L (Cell.cellLaw α)
    1 / (L:ℝ) ≤ f (n+1) - f n ∧ f (n+1) - f n ≤ costBound / (L:ℝ) := by
  intro f
  have ha := cell_admissible hL α
  have hp := (Nat.cast_pos.mpr (NeZero.pos L) : (0:ℝ) < L)
  have hm : 1 ≤ 96 * Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h0 : (L:ℝ)*f 0 = 0 := by simp [f,expectedHeight,run]
  have h₁ (j : ℕ) : increment L (Cell.cellLaw α) j =
      (L:ℝ)*f (j+1) - (L:ℝ)*f j := by
    rw [increment_eq_expectedHeight ha h, mul_sub]
  have h₂ := aging_bound (f := fun j => (L:ℝ)*f j) hm h0 (depth_mean_cost ha h)
    h₁ (mean_ages hL h) n
  rw [div_le_iff₀ hp,le_div_iff₀ hp,mul_comm _ (L:ℝ),← increment_eq_expectedHeight ha h]
  exact ⟨(increment_bounds ha h n).1,h₂⟩

lemma cost_observation (hL : 3 ≤ L) (h : IID P (letterLaw L (Cell.cellLaw α)) Z)
    {F : Surface L → ℝ} (hf : F = mean ∨ ∃ x : ZMod L, F = fun p => p x) :
    Monotone F ∧ ∀ j, (∫ ω, F (height (Z ω) j) ∂P) = expectedHeight L (Cell.cellLaw α) j := by
  have ha := cell_admissible hL α
  rcases hf with rfl|⟨x,rfl⟩
  · constructor
    · exact fun _ _ hkh => div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => hkh i) (Nat.cast_nonneg L)
    · intro j
      have hl : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
      unfold mean
      rw [integral_div,integral_finsetSum _ (fun x _ => prefix_integrable h j (fun p => p x))]
      simp only [column_expectation ha h,Finset.sum_const,Finset.card_univ,ZMod.card,
        nsmul_eq_mul,mul_div_cancel_left₀ _ hl]
  · exact ⟨fun _ _ hkh => hkh x,fun j => column_expectation ha h j x⟩

end TetrominoDeposition.Ring
