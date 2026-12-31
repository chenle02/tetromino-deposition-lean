/-
Le Chen. T:uniform-lower, statement only: the uniform lower bounds for the variance, for the
first absolute moment of the score and for its difference between two sites, at every fraction
in [0,1]. Book, Chapter 1, with the definitions of Chapter 14.
-/
module

public import TetrominoDeposition.Mix.FractionLimitTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

universe u

/-! ### The two first absolute moments, at slope zero

`G ω v y s` is the score G_s(v,y) of `IsScoreField`. -/

/-- M^st_s(0) = E|G_s(0,0) - E G_s(0,0)|. -/
def scoreSpread {S : Type*} [MeasurableSpace S] (P : Measure S) (G : S → ℝ → ℤ → ℝ≥0 → ℝ)
    (s : ℝ≥0) : ℝ :=
  ∫ ω, |G ω 0 0 s - ∫ ω', G ω' 0 0 s ∂P| ∂P

/-- J_s(0,r) = E|G_s(0,0) - G_s(0,r)|. -/
def scoreStep {S : Type*} [MeasurableSpace S] (P : Measure S) (G : S → ℝ → ℤ → ℝ≥0 → ℝ)
    (s : ℝ≥0) (r : ℤ) : ℝ :=
  ∫ ω, |G ω 0 0 s - G ω 0 r s| ∂P

/-! ### The four displays. The constants are given and every fraction follows -/

/-- E:uniform-lower: V_α(t) ≥ c t / √(1 + α t) from the flat start, in physical time, for
0 ≤ α ≤ 1 and t ≥ 0. -/
def LowerHeight (c : ℝ) : Prop :=
  ∀ (α : unitInterval) (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
    ∀ H, FlatSolution P N B H → ∀ t : ℝ≥0,
      c * (t / √(1 + (α : ℝ) * t)) ≤ variance (fun ω => (H ω 0 t : ℝ)) P

/-- E:uniform-clock: Σ_α(s,0) ≥ c s / √(1 + s) on the sticky clock, for 0 ≤ α ≤ 1 and s ≥ 0.
At α = 0 the score is that of the Brownian process. -/
def LowerClock (c : ℝ) : Prop :=
  ∀ (α : unitInterval) (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (G : S → ℝ → ℤ → ℝ≥0 → ℝ), IsScoreField α P G → ∀ s : ℝ≥0,
      c * (s / √(1 + (s : ℝ))) ≤ variance (fun ω => G ω 0 0 s) P

/-- E:uniform-first, first line: M^st_s(0) ≥ c s^(1/4) from the age s₀ on. -/
def LowerSpread (c s₀ : ℝ) : Prop :=
  ∀ (α : unitInterval) (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (G : S → ℝ → ℤ → ℝ≥0 → ℝ), IsScoreField α P G → ∀ s : ℝ≥0, s₀ ≤ s →
      c * (s : ℝ) ^ (1 / 4 : ℝ) ≤ scoreSpread P G s

/-- E:uniform-first, second line: J_s(0,r) ≥ c √r from the age s₀ on, for the integers r with
2 ≤ r ≤ c s / (1 + M^st_s(0))². The constant in the range is the constant of the bound. -/
def LowerSpace (c s₀ : ℝ) : Prop :=
  ∀ (α : unitInterval) (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (G : S → ℝ → ℤ → ℝ≥0 → ℝ), IsScoreField α P G → ∀ s : ℝ≥0, s₀ ≤ s →
      ∀ r : ℤ, 2 ≤ r → (r : ℝ) ≤ c * s / (1 + scoreSpread P G s) ^ 2 →
        c * √(r : ℝ) ≤ scoreStep P G s r

/-- **T:uniform-lower, statement only.** One absolute c > 0 serves the four displays, and one age
s₀, chosen before the fraction, serves the last two. -/
def UniformLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ LowerHeight.{u} c ∧ LowerClock.{u} c ∧
    ∃ s₀ : ℝ, LowerSpread.{u} c s₀ ∧ LowerSpace.{u} c s₀

end TetrominoDeposition.Mix
