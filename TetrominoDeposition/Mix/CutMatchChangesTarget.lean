/-
Le Chen. A part of the proof: `Exchange/MatchChangesTarget` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchChangesTarget
public import TetrominoDeposition.Mix.CutMatchBase
public import TetrominoDeposition.Exchange.MatchTarget
public import TetrominoDeposition.Mix.CutMatchAssign
public import TetrominoDeposition.Exchange.MatchAssign

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ Tag Copies)
open Shells Shells.Variables Shells.Lines
open Graphical (Counts)

/-- One change c of the pair of clocks and one event G serve all lines, at one radius. The lines
of a strip are given for each copy. For almost every pair in G and all allowed lines there is a set
of the randomness, of probability at least q, on which in all four assignments and strips
the lines are followed and every path that uses an addition seen there keeps to one of
them. Here Dc bounds the lines and D is the size of the box. -/
def EightChanges (μ : Measure AxisZ) (v : ℝ) (S : Spans) (r Dc D δ Hc e η q M : ℝ) : Prop :=
  ∃ σ : Fin 4 → ℝ, (∀ i, 10*Hc ≤ σ i) ∧
  ∃ (A : Type) (_ : MeasurableSpace A) (ρ : Measure A) (_ : IsProbabilityMeasure ρ)
    (pts : Exchange.Clock × Exchange.Clock → A → Bool → Set (ℝ × Tag))
    (c : Exchange.Clock × Exchange.Clock → A → Exchange.Clock × Exchange.Clock), Adds S r D pts c ∧
  (∀ X a k, ∀ q ∈ pts X a k, ∃ i,
    q.1 ∈ Ioo (stripStart r i) (stripStart r i+stripSpan i*r)) ∧
  ∀ (θ : Measure Exchange.Clock) [IsProbabilityMeasure θ], θ.map Subtype.val = μ →
    ((θ.prod θ).prod ρ).map (uncurry c) ≤ ENNReal.ofReal M • θ.prod θ ∧
    ∃ G : Set (Exchange.Clock × Exchange.Clock), MeasurableSet G ∧ 1-η ≤ (θ.prod θ).real G ∧
      (∀ X Y, SameStrips r X Y → (X ∈ G ↔ Y ∈ G)) ∧
      ∀ᵐ X ∂θ.prod θ, X ∈ G →
        ∀ l : ∀ i : Fin 4, Bool → Fin (stripLines i) → Datum,
          (∀ i k, Allowed Dc δ (stripSpan i) (l i k)) →
        ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal q ≤ ρ H ∧
          ∀ a ∈ H, ∀ (k k' : Bool) (i : Fin 4),
            let X' := assigned S r D (values (c X a)) k k'
            (∀ j, Follows S v (stripStart r i) r (stripSpan i) e (σ i)
              (l i (owner i k k') j) X') ∧
            Single S v (stripStart r i) r (stripSpan i) e (σ i) Hc (l i (owner i k k'))
              {z ∈ seen S r D (pts X a) k k' |
                z.1 ∈ Ioo (stripStart r i) (stripStart r i+stripSpan i*r)} X'

end TetrominoDeposition.Mix.CutMatching
