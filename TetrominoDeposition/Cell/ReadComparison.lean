/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.SupportBarrier
public import TetrominoDeposition.Cell.GeneratorClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {α : unitInterval} {u : ℝ}
  {A : Finset ℤ} {F : Profile ℝ → ℝ}
  {d : (Profile ℝ → ℝ) → ℝ → ℝ} {b : (Profile ℝ → ℝ) → ℝ}
  {s t T ε : ℝ} {n : ℕ}

/-- The comparison problem for all finite observations. The level
b measures the size of an observation on the zero profile. -/
structure ReadComparison (α : unitInterval) (u : ℝ)
    (d : (Profile ℝ → ℝ) → ℝ → ℝ) (b : (Profile ℝ → ℝ) → ℝ) : Prop where
  initial : ∀ {A F}, LocalRead A F → d F 0 ≤ 0
  step : ∀ {A F}, LocalRead A F → ∀ p, b (F ∘ siteLaunch u p) ≤ b F + 1
  upper : ∀ T : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {A F}, LocalRead A F → ∀ t, 0 ≤ t → t ≤ T →
    d F t ≤ A.card * C * Real.exp (b F)
  slope : ∀ {A F}, LocalRead A F → ContinuousOn (d F) (Ici 0) ∧
    ∃ f' : ℝ → ℝ, ∀ t, 0 ≤ t → HasDerivWithinAt (d F) (f' t) (Ici t) t ∧
      f' t ≤ localGenerator α u A (fun G => d G t) F

def belowFence (d : (Profile ℝ → ℝ) → ℝ → ℝ) (b : (Profile ℝ → ℝ) → ℝ)
    (ε s T : ℝ) (n : ℕ) :=
  ∀ {A F}, LocalRead A F → A.card ≤ 2 * (n+1) → ∀ t ∈ Icc s T,
    d F t ≤ fence ε (b F) ((n:ℝ)+1) s t

lemma generator_le {E : (Profile ℝ → ℝ) → ℝ} {c : ℝ}
    (α : unitInterval) (h : ∀ p ∈ tags A, E (F ∘ siteLaunch u p) - E F ≤ c) :
    localGenerator α u A E F ≤ A.card * c := by
  rw [← tag_sum α A,Finset.sum_mul]
  exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h p hp) (by positivity)

lemma fence_strict {k n X : ℝ} (hx : 0 < X) (hn : 0 < n) (hk : k ≤ 2 * n) :
    k * (4 * Real.exp 2 * X) < supportRate * n * X := by
  have h := mul_le_mul_of_nonneg_right hk (show 0 ≤ 4 * Real.exp 2 * X by positivity)
  unfold supportRate
  linarith [mul_pos hn hx]

end TetrominoDeposition.Cell
