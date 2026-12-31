/-
Le Chen. Independent sticky and supported clocks on the integer line. Book, Chapters 1, 2, 8
and 16.
-/
module

public import TetrominoDeposition.Cell.SplitTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- True selects the sticky (E) stream and false the supported (S) stream. -/
def stream (e : Bool) (n : Counts) (b : Bits) : Counts :=
  fun i t => if e then (splitAt n b i t).1 else (splitAt n b i t).2

def intensity (α : unitInterval) (e : Bool) : Time :=
  if e then fraction α else 1 - fraction α

/-- Exact decomposition on every regular input, for every bit array. -/
def Decomposition : Prop :=
  ∀ n : Counts, regular n → ∀ b : Bits,
    (∀ i t, stream true n b i t + stream false n b i t = n i t) ∧
    ∀ e, regular (stream e n b) ∧
      ∀ i t, ring (stream e n b) i t ↔ ring n i t ∧ b (i, leftLim (n i) t) = e

/-- All pairs (site, colour) index mutually independent path-valued
random variables. No launch occurs at a given deterministic cut, on
an event of probability one which may depend on that cut. -/
def IndependentStreams.{u} : Prop :=
  Decomposition ∧
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
    let X := fun (p : ℤ × Bool) ω => stream p.2 (N ω) (B ω) p.1
    (∀ p, Measurable (X p)) ∧ iIndepFun X P ∧
    (∀ p, HasIndepIncrements (fun t ω => X p ω t) P) ∧
    (∀ p, ∀ s t : Time, s ≤ t →
      HasLaw (fun ω => X p ω t - X p ω s) (poissonMeasure (intensity α p.2 * (t - s))) P) ∧
    (∀ᵐ ω ∂P, regular (N ω) ∧ ∀ e, regular (stream e (N ω) (B ω))) ∧
    ∀ t, ∀ᵐ ω ∂P, ∀ i, ¬ ring (N ω) i t ∧ ∀ e, ¬ ring (stream e (N ω) (B ω)) i t

end TetrominoDeposition.Cell
