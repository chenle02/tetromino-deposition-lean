/-
Le Chen. A part of the proof. The eight changes of the pair of clocks, one for each copy
and each strip of E:tt-four, from the prescribed lines of X09. This is a proposition, not
proved here. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchTarget
public import TetrominoDeposition.Exchange.MatchAssign

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Exchange.Match

open Cell (Tag Copies)
open Shells Shells.Variables Shells.Lines
open Graphical (Counts)

/-- The strips [-2r,-r], [-r,-r/2], [r/2,r], [r,2r]: starts and scaled durations. -/
def stripStart (r : ℝ) : Fin 4 → ℝ := ![-(2*r),-r,r/2,r]
def stripSpan : Fin 4 → ℝ := ![1,1/2,1/2,1]

/-- Two lines in strips 1 and 2, one line in strips 3 and 4. -/
def stripLines : Fin 4 → ℕ := ![2,2,1,1]

/-- The copy whose clocks the assignment (k,l) has in a strip at |x| ≤ D W_r. -/
def owner (i : Fin 4) (k l : Bool) : Bool := if i = 0 ∨ i = 3 then k else l

/-- One change c of the pair of clocks and one event G serve all lines. The lines of a strip
are given for each copy. For almost every pair in G and all allowed lines there is a set
of the randomness, of probability at least q, on which in all four assignments and strips
the lines are followed and every path that uses an addition seen there keeps to one of
them. Here Dc bounds the lines and D is the size of the box. -/
def EightChanges.{u} : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let Q := P.map (Cell.stored N B)
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v → Prescribed (Q.prod Q) S (v 0) →
  ∀ Dc D δ Hc e η : ℝ, 2 ≤ Dc → Dc+2 < D → 0 < δ → δ < 1 → Dc+1 < Hc → 0 < e → e < δ/20 →
    0 < η → η < 1 →
  ∃ q M r₀ : ℝ, 0 < q ∧ 0 < M ∧ S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
  ∃ σ : Fin 4 → ℝ, (∀ i, 10*Hc ≤ σ i) ∧
  ∃ (A : Type) (_ : MeasurableSpace A) (ρ : Measure A) (_ : IsProbabilityMeasure ρ)
    (pts : Clock × Clock → A → Bool → Set (ℝ × Tag))
    (c : Clock × Clock → A → Clock × Clock), Adds S r D pts c ∧
  (∀ X a k, ∀ q ∈ pts X a k, ∃ i,
    q.1 ∈ Ioo (stripStart r i) (stripStart r i+stripSpan i*r)) ∧
  ∀ (θ : Measure Clock) [IsProbabilityMeasure θ], θ.map Subtype.val = Q.prod Q →
    ((θ.prod θ).prod ρ).map (uncurry c) ≤ ENNReal.ofReal M • θ.prod θ ∧
    ∃ G : Set (Clock × Clock), MeasurableSet G ∧ 1-η ≤ (θ.prod θ).real G ∧
      (∀ X Y, SameStrips r X Y → (X ∈ G ↔ Y ∈ G)) ∧
      ∀ᵐ X ∂θ.prod θ, X ∈ G →
        ∀ l : ∀ i : Fin 4, Bool → Fin (stripLines i) → Datum,
          (∀ i k, Allowed Dc δ (stripSpan i) (l i k)) →
        ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal q ≤ ρ H ∧
          ∀ a ∈ H, ∀ (k k' : Bool) (i : Fin 4),
            let X' := assigned S r D (values (c X a)) k k'
            (∀ j, Follows S (v 0) (stripStart r i) r (stripSpan i) e (σ i)
              (l i (owner i k k') j) X') ∧
            Single S (v 0) (stripStart r i) r (stripSpan i) e (σ i) Hc (l i (owner i k k'))
              {z ∈ seen S r D (pts X a) k k' |
                z.1 ∈ Ioo (stripStart r i) (stripStart r i+stripSpan i*r)} X'

end TetrominoDeposition.Exchange.Match
