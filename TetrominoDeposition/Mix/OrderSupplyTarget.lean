/-
Le Chen. Statement only: T:mix-order at every fraction 0 <
α ≤ 1, from the estimates of the units before it. Book, Chapters 1 and 19.
-/
module

public import TetrominoDeposition.Mix.OrderTarget
public import TetrominoDeposition.Mix.DiameterTarget
public import TetrominoDeposition.Mix.DisplacementTarget
public import TetrominoDeposition.Mix.DyadicTarget
public import TetrominoDeposition.Mix.ScaleTarget
public import TetrominoDeposition.Mix.ShortfallTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

universe u

/-! ### The clauses at one fraction

Clauses 2, 3, 5, 6 and 7 of `OrderTarget` with the fraction as an argument. The text after the
fraction is that of the clause. Clause 1 holds at α = 0 as well, and Clause 4 already asks for
α > 0, so these two are used as they stand. -/

/-- Clause 2 at α. -/
def VarianceAt (α : unitInterval) (c C : ℝ) : Prop :=
  FlatScores.{u} α fun P G => ∀ s : ℝ≥0,
    let X := fun ω => G ω s
    let r := (s : ℝ) * (1 + (s : ℝ)) ^ (-(1 / 3) : ℝ)
    MemLp X 2 P ∧ c * r ≤ variance X P ∧ variance X P ≤ C * r

/-- Clause 3 at α. -/
def SpeedGainAt (α : unitInterval) (c C h₀ : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ScoreSpeed.{u} α g ∧
    ∀ v : ℝ, |v| ≤ h₀ → c * v ^ 2 ≤ g v - g 0 ∧ g v - g 0 ≤ C * v ^ 2

/-- Clause 5 at α. -/
def DeficitAt (α : unitInterval) (c C s₀ : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ScoreSpeed.{u} α g ∧ FlatScores.{u} α fun P G =>
    ∀ s : ℝ≥0, s₀ ≤ s →
      let m := ∫ ω, G ω s ∂P
      let r := (s : ℝ) ^ (1 / 3 : ℝ)
      (c * r ≤ s * g 0 - m ∧ s * g 0 - m ≤ C * r) ∧
      c * r ≤ ∫ ω, |G ω s - m| ∂P ∧ ∫ ω, |G ω s - m| ∂P ≤ C * r

/-- Clause 6 at α. -/
def ScoreTailAt (α : unitInterval) (c C s₀ : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ScoreSpeed.{u} α g ∧ FlatScores.{u} α fun P G =>
    ∀ s : ℝ≥0, s₀ ≤ s → ∀ a : ℝ, 0 < a →
      P.real {ω | a * (s : ℝ) ^ (1 / 3 : ℝ) < |G ω s - s * g 0|} ≤ C * Real.exp (-c * a)

/-- Clause 7 at α and at one order q. -/
def ScoreNormAt (α : unitInterval) (q lo hi s₀ : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ScoreSpeed.{u} α g ∧ FlatScores.{u} α fun P G =>
    ∀ s : ℝ≥0, s₀ ≤ s → ∀ x : ℝ, x = ∫ ω, G ω s ∂P ∨ x = s * g 0 →
      let Y := fun ω => G ω s - x
      let r := (s : ℝ) ^ (1 / 3 : ℝ)
      MemLp Y (ENNReal.ofReal q) P ∧
      lo * r ≤ (eLpNorm Y (ENNReal.ofReal q) P).toReal ∧
      (eLpNorm Y (ENNReal.ofReal q) P).toReal ≤ hi * r

/-- **T:mix-order at every positive fraction.** One choice of c, C, s₀, h₀, made before the
fraction, serves the seven clauses. The constants of the norms come after the order q and
before the fraction. Only Clause 1 includes α = 0. The Brownian model is not part of this
statement. -/
def PositiveOrder : Prop :=
  ∃ c C s₀ h₀ : ℝ, 0 < c ∧ c < C ∧ 1 ≤ s₀ ∧ 0 < h₀ ∧
    Clause1.{u} c C ∧
    (∀ α : unitInterval, 0 < (α : ℝ) → VarianceAt.{u} α c C) ∧
    (∀ α : unitInterval, 0 < (α : ℝ) → SpeedGainAt.{u} α c C h₀) ∧
    Clause4.{u} c C h₀ ∧
    (∀ α : unitInterval, 0 < (α : ℝ) → DeficitAt.{u} α c C s₀) ∧
    (∀ α : unitInterval, 0 < (α : ℝ) → ScoreTailAt.{u} α c C s₀) ∧
    ∀ q : ℝ, 1 ≤ q → ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
      ∀ α : unitInterval, 0 < (α : ℝ) → ScoreNormAt.{u} α q lo hi s₀

/-- E:mix-17 in physical time: for α t ≥ 1 the variance of the height is of the order
α^(-1/3) t^(2/3), with constants chosen before the fraction. The book has it for α t ≥ T. It is a
consequence of `PositiveOrder`, by its Clause 1 (E:mix-18). -/
def PhysicalLarge : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
      ∀ H, FlatSolution P N B H → ∀ t : ℝ≥0, 1 ≤ (α : ℝ) * t →
        let X := fun ω => (H ω 0 t : ℝ)
        let r := (α : ℝ) ^ (-(1 / 3) : ℝ) * (t : ℝ) ^ (2 / 3 : ℝ)
        MemLp X 2 P ∧ c * r ≤ variance X P ∧ variance X P ≤ C * r

/-- **Unit Z1.** The inputs are E:mix-2 (B9), E:mix-16 (G5), E:mix-13 (B9), L:mix-a7 (B7) and
L:mix-a53 (C10). At bounded ages T:single-variance is used, and for the speeds L:power-score. Both
are theorems of the library, so they are not inputs. -/
def OrderSupply : Prop :=
  UniformScale.{u} → UniformCube.{u} → UniformDeviation.{u} → UniformDisplacement.{u} →
    UniformLoss.{u} → PositiveOrder.{u}

end TetrominoDeposition.Mix
