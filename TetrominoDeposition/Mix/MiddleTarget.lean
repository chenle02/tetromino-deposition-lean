/-
Le Chen. First part, statement only: L:mix-inside (weights for the
crossings of a band) and L:mix-a57 (the middle sites of near maximizers), with constants
common to all fractions 0 < α ≤ 1. Every probability is for the law of the film, which is a
pair of independent copies of the clocks, or for two independent films. A duration h is h / α
in physical time, and a cost K A counts launches, so it is K A / d there. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.WideTarget
public import TetrominoDeposition.Mix.RepeatTarget
public import TetrominoDeposition.Shells.Interior.Flow
public import TetrominoDeposition.Shells.Interior.Midpoints

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Shells
open Shells.Interior (Light Covered Mid Near)

/-- The speed at the slope zero in physical time, by which the histories of the film are priced. -/
def filmSpeed {S : Type*} [MeasurableSpace S] (X : Diagram S) : ℝ :=
  Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0

/-- **L:mix-inside.** In a band of duration t / 8 and radius D A², put weights on the sites of the
two faces and of both layers of each launch. Except with probability ρ there are weights of total
less than k such that every crossing that costs at most D A collects at least one. The number k
depends on D and ρ only. -/
def UniformBandWeights.{v} : Prop :=
  ∀ D ρ : ℝ, 1 ≤ D → 0 < ρ → ∃ (k : ℕ) (t₁ : ℝ), 0 < k ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
      ∀ (a : ℝ) (y : ℤ), ∃ E, Reads (fun Y =>
        ¬ Light a (a + t / X.α / 8) (filmSpeed X) (D * (A / X.d))
          (siteWindow y (D * A ^ 2)) Y k) E ∧ (filmLaw X).real E ≤ ρ

/-- **L:mix-a57**, the cover. The middle sites of all paths between pairs within K A² of y, each
within b A of the best path for its own pair, are covered by M intervals of length h A², except
with probability δ. The number M is chosen before the length h. -/
def UniformMiddleCover.{v} : Prop :=
  ∀ K δ : ℝ, 1 ≤ K → 0 < δ → ∃ M : ℕ, ∀ h : ℝ, 0 < h → ∃ b₀ t₁ : ℝ, 0 < b₀ ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
      ∀ b ∈ Ioc (0:ℝ) b₀, ∀ (a : ℝ) (y : ℤ), ∃ E, Reads (fun Y =>
        ¬ Covered M (h * A ^ 2) (Mid a (t / X.α) y (K * A ^ 2) (b * (A / X.d)) Y)) E ∧
          (filmLaw X).real E ≤ δ

/-- **L:mix-a57**, two independent copies. Their sets of middle sites come within h A² of each
other with probability at most δ. -/
def UniformMiddleGap.{v} : Prop :=
  ∀ K δ : ℝ, 1 ≤ K → 0 < δ → ∃ h b t₁ : ℝ, 0 < h ∧ 0 < b ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
      ∀ (a : ℝ) (y : ℤ), ∃ E, ReadsPair (fun Y =>
        let Z := Mid a (t / X.α) y (K * A ^ 2) (b * (A / X.d))
        Near (h * A ^ 2) (Z Y.1) (Z Y.2)) E ∧ ((filmLaw X).prod (filmLaw X)).real E ≤ δ

/-- L:mix-inside from L:mix-a7 (E:mix-10) and the loss of L:mix-a46. The flow argument
(`Shells.Interior.bandFlow`), the comparison of certificates (L:tt-certs) and its limit in the mesh
(`Shells.Interior.bandTransfers`) are proved at every fraction, so they are not inputs. -/
def BandWeightsSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformDisplacement.{v} → UniformBoxLoss.{v} →
    UniformBandWeights.{v}

/-- L:mix-a57, the cover, from L:mix-a44 (C6), the fixed case of L:mix-a52 (C10) and
L:mix-inside. -/
def MiddleCoverSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformOrdinary.{v} → UniformWide.{v} →
    UniformBandWeights.{v} → UniformMiddleCover.{v}

/-- L:mix-a57, two copies, from the cover by averaging over translates. -/
def MiddleGapSupply.{v} : Prop :=
  UniformScale.{v} → UniformMiddleCover.{v} → UniformMiddleGap.{v}

end TetrominoDeposition.Mix
