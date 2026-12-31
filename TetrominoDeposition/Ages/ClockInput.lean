/-
Le Chen. Primitive line and clock inputs for the conditional age estimates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Horizon
public import TetrominoDeposition.Exchange.StartsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ages

open Graphical

open Cell

/-- The existing line statements for composition, planar exchange,
reflection, measurable extrema, deterministic restarts and fresh regions. -/
def LineInput.{v} : Prop :=
  PassageComposition ∧ Exchange.ExchangeStarts ∧ CellTilt.{v} ∧
  ScoreLaws.{v} ∧ MarkedRestart.{v} ∧ FreshRegions.{v}

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- Relative record on a deterministic sticky slab. Counts restart at a. -/
def piece (a p : ℝ) (ω : Ω) : ClockField :=
  through (fun _ => X.physical p)
    (restart (fun _ => X.physical a) (fieldOf (X.N ω) (X.B ω)))

def KernelInput : Prop :=
  (∀ᵐ ω ∂X.law, good (X.N ω) ∧ exactDepth (X.N ω)) ∧
  (∀ a : ℝ, 0 ≤ a → ∀ p : ℝ, 0 ≤ p → ∀ i : ℤ,
    IdentDistrib (fun ω (b : Tag) => X.piece a p ω (b.1+i,b.2))
      (X.record p) X.law X.law) ∧
  (∀ p : ℝ, 0 ≤ p → ∃ R : ClockField → ℤ → ℤ → ℤ → Prop,
    (∀ x y k, MeasurableSet {f | R f x y k}) ∧
    ∀ a : ℝ, 0 ≤ a → ∀ i : ℤ, ∀ᵐ ω ∂X.law, ∀ x y k : ℤ,
      let w := X.slab a p
      R (fun b => X.piece a p ω (b.1+i,b.2)) x y k ↔
        passage (X.N ω) (marks (X.B ω)) w.val.1 w.val.2 (x+i) (y+i) = ↑k) ∧
  ∀ p : ℝ, 0 ≤ p → ∀ u v s t : ℝ,
    X.law.real {ω | s < X.score 0 p u 0 ω} * X.law.real {ω | t < X.score 0 p v 0 ω} ≤
    X.law.real {ω | s < X.score 0 p u 0 ω ∧ t < X.score 0 p v 0 ω}

/-- Input for the final elementary connection only. A reach event depends
on E alone. The centred noise has conditional second moment at most τ,
stated by integration on every E event. No horizon scales enter. -/
def NoiseInput (C : ℝ) : Prop :=
  let E := fun ω => stream true (X.N ω) (X.B ω)
  ∀ D : ℝ, 1 ≤ D → ∀ x : ℤ, |(x : ℝ)| ≤ D →
    let τ := C*D
    ∃ A : Set Counts, MeasurableSet A ∧ 11/12 ≤ X.law.real (E ⁻¹' A) ∧
    ∃ W : Ω → ℝ, Integrable W X.law ∧ Integrable (fun ω => (W ω)^2) X.law ∧
      (∀ U : Set Counts, MeasurableSet U →
        (∫ ω in E ⁻¹' U, W ω ∂X.law) = 0 ∧
        (∫ ω in E ⁻¹' U, (W ω)^2 ∂X.law) ≤ τ * X.law.real (E ⁻¹' U)) ∧
      ∀ᵐ ω ∂X.law, E ω ∈ A → ∃ q, X.HasScore 0 τ 0 x 0 ω q ∧ W ω ≤ q

end Diagram

end TetrominoDeposition.Ages
