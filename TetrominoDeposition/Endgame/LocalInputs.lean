/-
Le Chen. Inputs to restriction at a deterministic terminal site and time. Book, Chapter 16.
See Chapter 15 for the fixed penalty and flat score estimates.
-/
module

public import TetrominoDeposition.Endgame.LocalPaths
public import TetrominoDeposition.Cell.VelocityTarget
public import TetrominoDeposition.Cell.GaussianTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The constant multiplies the moment, before taking the q-th root. -/
def Moment (P : Measure Ω) (Y : Ω → ℝ) (q C u : ℝ) : Prop :=
  AEMeasurable Y P ∧ Integrable (fun ω => |Y ω| ^ q) P ∧
    (∫ ω, |Y ω| ^ q ∂P) ≤ C * u ^ q

/-- Uniform in the center. The right side of the norm estimate is of order √n. -/
def Oscillation (μ : Gaussian.Law) : Prop :=
  ∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ y : ℤ, Moment μ (Gaussian.oscillation n y) q C (Real.sqrt n)

def Scales (D : LocalData Ω) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ t : ℕ in atTop, 1 ≤ D.B t ∧ D.B t ≤ t ∧
    1 ≤ D.B (2*t) ∧ D.B (2*t) ≤ A * D.B t

/-- All earlier cuts simultaneously at this deterministic (s,y).
A violation is witnessed by one realized reward, never by an unreachable site. -/
def penaltyEvent (D : LocalData Ω) (s : Time) (y : ℤ) (B z : ℝ) : Set Ω :=
  {ω | ∃ r : Time, r ≤ s ∧ ∃ x q : ℤ,
    q ∈ weightsAt (D.N ω) (marks (D.A ω)) r s x y ∧
    z * B < (q : ℝ) - ((s : ℝ) - r) * D.v + distance x y / (2*B)}

def TerminalPenalty (P : Measure Ω) (D : LocalData Ω) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ t : ℕ in atTop,
    ∀ s : Time, s ≤ 2 * (t : Time) → ∀ (y : ℤ) (z : ℝ), 1 ≤ z →
      P.real (penaltyEvent D s y (D.B (2*t)) z) ≤ C * Real.exp (-c*z)

/-- The two estimates at age s with the common large horizon 2t. -/
def FlatTails (P : Measure Ω) (D : LocalData Ω) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ t : ℕ in atTop,
    ∀ s : Time, s ≤ 2 * (t : Time) → ∀ (y : ℤ) (z : ℝ), 1 ≤ z →
      P.real {ω | z * D.B (2*t) <
          |height (D.N ω) (D.A ω) s y 0 - (s : ℝ) * D.v|} +
        P.real {ω | missed .start y (z * D.width (2*t)) (D.N ω) (D.A ω) s 0}
          ≤ C * Real.exp (-c*z)

end TetrominoDeposition.Endgame
