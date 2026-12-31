/-
Le Chen. T:sh-order, I12b. The sharp B2 bound in P:sh-bar-exchange. Book, Chapter 20.
Uses the encounters of UprightEarlyTarget and the normalized family. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightEarlyTarget
public import TetrominoDeposition.Sh.UprightShellsTarget
public import TetrominoDeposition.Sh.UprightCountTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical (Counts Clocks)
open Shells.Variables (Scales)

universe u

/-- Count each integer pair once, using all ages and either layer.
The real exponent p is fixed before the horizon and both lists. -/
def Sharp (S : Scales) : Prop :=
  ∀ C₀ c₀ D p ε : ℝ, 2 ≤ C₀ → 0 < c₀ → 1 ≤ D → 1 ≤ p → 0 < ε →
    ∃ C n₀ : ℝ, 0 < C ∧ 1 ≤ n₀ ∧
    ∀ d : Data, n₀ ≤ d.n → d.Allowed S C₀ c₀ →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      MemLp (d.count D ∘ N) (ENNReal.ofReal p) P ∧
        lpNorm (d.count D ∘ N) (ENNReal.ofReal p) P ≤ C * d.n ^ ε

/-- X03 for the counted pairs of the normalized family, in the
moment convention of Exchange.Family.CountMoments. -/
def FamilyCount (S : Scales) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ (ζ a : ℝ) (G : Set Ω),
    ζ ∈ Ioo (0 : ℝ) (1/2) → a ∈ Icc (0 : ℝ) (eta S / 4) →
    Exchange.GoodSet P N (fun _ _ => true) ζ G →
    (uprightFamily N S.B ζ a G).CountMoments P

end TetrominoDeposition.Sh.Upright.Cuts

namespace TetrominoDeposition.Sh

open Shells.Variables Upright.Cuts

/-- Use the same speed, scale and ordinary clock law for the shell
estimates, A4 and the whole B2 range. -/
structure UprightCutCount.{u} : Prop where
  sharp : UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g → 0 ≤ g 0 →
    Upright.Intervals.{u} S (g 0) → Upright.Swaps.Estimates.{u} S (g 0) →
    Upright.Counting.Estimate.{u} S (g 0) → Upright.Cuts.Readers → SizeTails.{u} S →
    Crude.{u} S → Early.{u} S → Sharp.{u} S
  family : ∀ S : Scales, Upright.Cuts.Readers → Sharp.{u} S → FamilyCount.{u} S

end TetrominoDeposition.Sh
