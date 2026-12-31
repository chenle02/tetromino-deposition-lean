/-
Le Chen. Removing exits from a finite comparison on the line. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.PriceGainTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Classical Topology

namespace Competition

def packet (t : Time) (q : ℕ) (n : Counts) (B : Bits) :=
  supplied (-q : ℤ) (2*q+2) n B t

/-- An exit is a vacancy outside the enlarged interval just before
a launch. The check includes ordinary launches and extra launches. -/
def exits (p : Race) (t : Time) (q : ℕ) (n : Counts) (B : Bits) : Prop :=
  ¬ inside (-q : ℤ) (2*q+2) p (packet t q n B)

/-- The unrestricted assignment on the finite input, counted only
if the vacancy has stayed inside the interval. -/
def safeGain (y : ℤ) (u b : ℝ) (t : Time) (q : ℕ) (n : Counts) (B : Bits) : ℝ :=
  let p := runPair y u b
  let w := packet t q n B
  if exits p t q n B then 0 else
    priced (y+1) u b (lineWord p w) - priced y u b (keepOrdinary w)

end Competition

open Competition

/-- No boundary loss in the increasing boxes. The eventual inclusion
is simultaneous in the marks, prices and tilts. Lost moments of
each fixed natural order vanish uniformly in the price, with the
slope, separation, duration and clock law held fixed. -/
def BoxExit.{v} : Prop :=
  ∀ y : ℤ, 1 ≤ y → ∀ t : Time,
    (∀ n : Counts, good n → ∀ᶠ q : ℕ in atTop, ∀ (B : Bits) (u b : ℝ),
      let p := runPair y u b
      let w := packet t q n B
      ¬ exits p t q n B ∧
      Competition.moved (-q : ℤ) (2*q+2) p w = lineWord p w) ∧
    ∀ (u : ℝ) (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits),
      MarkedClocks α P N B →
        let E := fun q b => {ω | exits (runPair y u b) t q (N ω) (B ω)}
        let D := fun q b ω => boxGain y u b t q (N ω) (B ω)
        let G := fun q b ω => safeGain y u b t q (N ω) (B ω)
        (∀ q b, MeasurableSet (E q b) ∧ Integrable (G q b) P ∧ ∀ ω, 0 ≤ G q b ω) ∧
        (∀ q, MeasurableSet {ω | ∃ b, ω ∈ E q b}) ∧
        Tendsto (fun q => P.real {ω | ∃ b, ω ∈ E q b}) atTop (𝓝 0) ∧
        (∀ k : ℕ, (∀ q b, Integrable (fun ω => D q b ω ^ k) P) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ b : ℝ,
            (∫ ω in E q b, D q b ω ^ k ∂P) < ε) ∧
        ∀ b : ℝ, Tendsto (fun q => ∫ ω, G q b ω ∂P) atTop
          (𝓝 (hinge P N B t (y+1) u b - hinge P N B t y u b))

end TetrominoDeposition.Cell
