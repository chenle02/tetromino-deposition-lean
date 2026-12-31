/-
Le Chen. From the line scales to powers at the ring crossover. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ScaleEstimates.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Crossover

/-- Row 8B. Use the squared line scale and keep every original match.
The two speed differences, both rates and every experiment use the
same pair of factors. Both rows of the new table hold at the crossover. -/
def Substitution.{u} : Prop :=
  ∀ (B : ℝ → ℝ) (L₀ : ℕ) (s₇ s₈ k K a A : ℝ),
    6 ≤ L₀ → 1 ≤ s₇ → 0 < k → k ≤ K →
    (∀ t : ℝ, s₇ ≤ t → 0 < B t) → MonotoneOn B (Set.Ici s₇) →
    1 ≤ s₈ → 0 < a → a ≤ A →
    (∀ t : ℝ, s₈ ≤ t → bounds a A ((B t)^2) (t^(2/3:ℝ))) →
    let s := max s₇ s₈
    ∃ (L₁ : ℕ) (c C : ℝ), L₀ ≤ L₁ ∧ 0 < c ∧ c ≤ k ∧ K ≤ C ∧
      ∀ (L : ℕ) [NeZero L], L₁ ≤ L →
        let l := (L : ℝ)
        s ≤ l^(3/2:ℝ) ∧
        ∀ T : ℝ, s₇ ≤ T → (B T)^2 = l →
          s ≤ T ∧ bounds c C T (l^(3/2:ℝ)) ∧
          (∀ gap : ℝ, T * gap = Real.sqrt l →
            bounds c C gap (1/l) ∧
            ∀ x y : ℝ, k * gap ≤ x → x ≤ y → y ≤ K * gap →
              bounds c C x (1/l) ∧ bounds c C y (1/l)) ∧
          (∀ x : ℝ, bounds k K x (l/T) → bounds c C x (1/Real.sqrt l)) ∧
          (∀ x : ℝ, bounds k K x (1/T) → bounds c C x (1/l^(3/2:ℝ))) ∧
          ∀ t : ℝ, s ≤ t →
            ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
              (H : Ω → Surface L), ScaleTable P H B T t k K → table P H c C t

end TetrominoDeposition.Ring
