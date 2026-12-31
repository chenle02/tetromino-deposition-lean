/-
Le Chen. The gain in expectation from splitting the clocks of one block. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ArcGain.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical Lift ArcGain

/-- 4J · BlockGain (P:rc-speed). The inputs of 4G (line shortfall, join at D = 1, strict upper
ratio) and of 4I (join at D = 3, as), with one penalty. k and L₀ come before the width; the
duration r after L and T, before the model. A block (t, u] lasts 2T + r. For any real end
prices f, g on C_{2L}, the clocks of C_{2L} beat the clocks of C_L duplicated by k A in
expectation, A = √L. -/
def BlockGain.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a b R : ℝ), Box.firstRatios B t₀ a R →
    a < b → b < 1/2 → (∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b) →
    ∀ (F c : ℝ), 0 < F → 0 < c →
    ∀ (δ t₁ : ℝ) (p : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < p D) →
    ∀ (C₁ p₁ C₃ p₃ : ℝ), 0 < C₁ → 0 < p₁ → 0 < C₃ → 0 < p₃ →
    ∃ (k : ℝ) (L₀ : ℕ), 0 < k ∧ 6 ≤ L₀ ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L : ℝ) →
      ∃ r : Time, (r : ℝ) ≤ T ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (K : Ω → Cell.Bits), MarkedClocks α P N K →
        let v := Cell.velocity P N (Cell.marks ∘ K) 0
        Box.fullPenalty P N K v B t₀ F c → Box.lineShortfall P N K v B δ t₁ p →
        Box.fullJoin P N K v B 1 C₁ p₁ → Box.fullJoin P N K v B 3 C₃ p₃ →
        ∀ t u : Time, (u : ℝ) - t = 2 * T + r →
          let split := fun ω =>
            (word (2*L) (N ω) (K ω) u).drop (total (sites (2*L) (N ω)) t)
          let dup := fun ω =>
            doubled ((word L (N ω) (K ω) u).drop (total (sites L (N ω)) t))
          ∀ f g : Surface (2*L),
            Integrable (fun ω => top f g (split ω)) P ∧
            Integrable (fun ω => top f g (dup ω)) P ∧
            k * Real.sqrt (L : ℝ) ≤ (∫ ω, top f g (split ω) ∂P) - ∫ ω, top f g (dup ω) ∂P

end TetrominoDeposition.Ring
