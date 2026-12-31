/-
Le Chen. Second part, statement only: L:mix-a58 (two disjoint paths in a
band) and L:mix-a59 (meetings inside a cylinder), with constants common to all fractions 0 < α
≤ 1. The law and the units are those of `Mix/MiddleTarget.lean`. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.MiddleTarget
public import TetrominoDeposition.Shells.Interior.Proximity
public import TetrominoDeposition.Shells.Interior.Cylinder

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Shells
open Shells.Interior (ClosePair Priced)

/-- **L:mix-a58.** Two paths that start within K A² of y, cost at most K A each and share no site on
any layer stay within h A² of each other throughout with probability at most δ. -/
def UniformCloseLimit.{v} : Prop :=
  ∀ K δ : ℝ, 1 ≤ K → 0 < δ → ∃ h t₁ : ℝ, 0 < h ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
      ∀ (a : ℝ) (y : ℤ), ∃ E, Reads (ClosePair (filmSpeed X) a (t / X.α) y (K * A ^ 2)
        (K * (A / X.d)) (h * A ^ 2)) E ∧ (filmLaw X).real E ≤ δ

/-- **L:mix-a59.** In the cylinder of duration t and radius D A² about y, with any offers on any
list of pairs of ends, take the confined paths within σ A of the best offered score that stay
within (D - d') A² of y. Except with probability ξ, any two of them are at most w A² apart on all
layers and meet in every interval of length β t. The offers are arbitrary, or independent of the
clocks with any law. -/
def UniformInside.{v} : Prop :=
  ∀ D d' β ξ w : ℝ, 0 < d' → d' < D → β ∈ Ioo (0:ℝ) 1 → 0 < ξ → 0 < w →
    ∃ σ t₁ : ℝ, 0 < σ ∧ 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
        ∀ (a : ℝ) (y : ℤ) (m : ℕ) (ends : Fin m → ℤ × ℤ),
          Priced (filmLaw X) a (t / X.α) y (D * A ^ 2) ((D - d') * A ^ 2) (σ * (A / X.d))
            (w * A ^ 2) (β * (t / X.α)) ξ ends

/-- L:mix-a58 from L:mix-a7 (E:mix-10), L:mix-a33 (E:mix-44) and the two-copy part of L:mix-a57.
The passage to two independent fields (`Shells.Interior.bandTransfers`) is proved. -/
def CloseLimitSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformDisplacement.{v} → UniformCostPieces.{v} →
    UniformMiddleGap.{v} → UniformCloseLimit.{v}

/-- L:mix-a59 from the convex cost (L:mix-dual, E:mix-54), L:mix-cost, L:mix-a44, the fixed case of
L:mix-a52 (C10) and L:mix-a58. -/
def InsideSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformDualCost.{v} → UniformSupportLines.{v} →
    UniformCosts.{v} → UniformOrdinary.{v} → UniformWide.{v} → UniformCloseLimit.{v} →
      UniformInside.{v}

end TetrominoDeposition.Mix
