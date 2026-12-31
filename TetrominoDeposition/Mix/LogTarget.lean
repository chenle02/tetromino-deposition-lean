/-
Le Chen. Second part, statement only: spatial differences and
fluctuations at a tilt, with absolute constants for all positive sticky fractions. Book,
Chapter 14 (E:power-log-scale, L:power-log) and its tilted meeting estimate; Chapter 13
(L:power-meeting).
-/
module

public import TetrominoDeposition.Ages.ScoreInput
public import TetrominoDeposition.Cell.MeetingTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages Cell

/-- J_s(u,n) of E:power-log-scale: the mean absolute difference of the scores at the
sites 0 and n, each measured from the initial line at its own output. -/
def spread {S : Type*} [MeasurableSpace S] (X : Diagram S) (s u : ℝ) (n : ℕ) : ℝ :=
  ∫ ω, |X.score 0 s u 0 ω - X.score 0 s u n ω| ∂X.law

/-- q_s of E:power-log-scale at the fraction α. -/
def logGain (α s : ℝ) : ℝ := α / Real.log (2+s) + 1 / Real.log (2+s)^4

/-- L:power-log for 0 < α ≤ 1. The constants are absolute: they are chosen before the fraction,
the realization and the slope. X.fluct s u is the book's first absolute moment at (s,u). -/
def UniformLog.{v} : Prop :=
  ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s u : ℝ), s₀ ≤ s →
      c * s^((1:ℝ)/4) * √(logGain X.α s) ≤ X.fluct s u ∧
      ∀ n : ℕ, 2 ≤ n → (n:ℝ) * (1 + X.fluct s u)^2 ≤ c * s →
        c * ((n:ℝ)-1) * logGain X.α s^2 ≤ spread X s u n * (1 + spread X s u n)

/-- L:power-meeting at every slope, on the sticky clock, with one absolute constant.
The two selected paths start at the sites 0 and m at age s and are read k units
back. Ties go left first (β = 0) or by fair priorities (β = 1/2). -/
def UniformMeeting.{v} : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (β : unitInterval) (R : S → Bits),
      (β = 0 ∨ (β:ℝ) = 1/2) → Priorities β X.law X.N X.B R →
      let Z := fun (u s k : ℝ) (y : ℤ) (ω : S) =>
        ancestor (u / X.d) (X.physical (s-k)) (X.physical s) ((X.N ω, X.B ω), R ω) y
      ∀ u s k : ℝ, 1 ≤ k → k ≤ s → ∀ m : ℕ, 1 ≤ m → ∀ a b η : ℝ, 0 ≤ b →
        X.law.real {ω | X.score 0 s u 0 ω ∉ Icc a (a+b)} ≤ η →
        X.law.real {ω | Z u s k 0 ω ≠ Z u s k m ω} ≤ C * (η + (m:ℝ) * (1+b)^2 / k)

end TetrominoDeposition.Mix
