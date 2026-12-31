/-
Le Chen. Statement only: L:mix-n-41 (E:mix-n-41-1, E:mix-n-41-2), with
constants common to all fractions 0 < α ≤ 1. Its consequence E:mix-43 is in PowerRatioTarget.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ExcessTarget
public import TetrominoDeposition.Mix.PowerRatioTarget
public import TetrominoDeposition.Mix.ShortfallTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)

/-- **L:mix-n-41.** One multiple J, one factor θ < 1, one first age T and one saving κ hold at all
fractions. In this order: the strict drop of A²/s from s to J s; the power bound for the scale; the
power bound for the variance of the flat score; the power bound for the gain of the speed at
slopes up to T^(-1/2). The saving κ is ϵ in the book. -/
def UniformPowerSaving.{v} : Prop :=
  ∃ T J θ κ C : ℝ, 1 ≤ T ∧ 1 < J ∧ 0 < θ ∧ θ < 1 ∧ 0 < κ ∧ κ ≤ 1/8 ∧ 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      (∀ s A B : ℝ, T ≤ s → IsScale X s A → IsScale X (J * s) B →
        B ^ 2 / (J * s) ≤ θ * (A ^ 2 / s)) ∧
      (∀ s t A B : ℝ, T ≤ s → s ≤ t → IsScale X s A → IsScale X t B →
        B / A ≤ θ ^ (-(1/2) : ℝ) * (t / s) ^ (1/2 - κ)) ∧
      (∀ s t : ℝ, T ≤ s → s ≤ t →
        MemLp (X.score 0 t 0 0) 2 X.law ∧
        variance (X.score 0 t 0 0) X.law ≤
          C / θ * (t / s) ^ (1 - 2 * κ) * variance (X.score 0 s 0 0) X.law) ∧
      ∀ h H : ℝ, 0 < h → h ≤ H → H ≤ T ^ (-(1/2) : ℝ) →
        X.speed h - X.speed 0 ≤ θ ^ (-(1 / (1 - 2 * κ))) *
          (h / H) ^ (1 + 4 * κ / (1 - 2 * κ)) * (X.speed H - X.speed 0)

end TetrominoDeposition.Mix
