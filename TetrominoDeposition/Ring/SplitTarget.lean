/-
Le Chen. The independent sources used for splitting. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PairTarget
public import TetrominoDeposition.Ring.Jump
public import TetrominoDeposition.Cell.StreamsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {M : ℕ} [NeZero M]

def earlier {D : Type} [DecidableEq D] (a : ℕ → D) (k : ℕ) :=
  ((Finset.range k).filter fun j => a j = a k).card

def readRow {D E : Type} [DecidableEq D] (a : ℕ → D) (u : D × ℕ → E) (k : ℕ) :=
  u (a k, earlier a k)

abbrev Sources (M : ℕ) := ZMod M × Bool
abbrev JarRows (M : ℕ) := Sources M × ℕ → Mark
abbrev Slot (M : ℕ) := Sources M × Mark

/-- Read the bit at the site arrival, then the jar mark at the
corresponding coloured arrival. Both ordinals start at zero. -/
def colourRanks (M : ℕ) [NeZero M] (n : Counts) (b : Cell.Bits) (k : ℕ) : Sources M :=
  let a := anchor (sites M n)
  (a k,readRow (fun j => ((a j).val : ℤ)) b k)

def choices (n : Counts) (b : Cell.Bits) (u : JarRows M) (k : ℕ) : Slot M :=
  let a := colourRanks M n b
  (a k,readRow a u k)

variable {Ω : Type*} [MeasurableSpace Ω]

def SplitInputs (θ : unitInterval) (μ : Measure Mark) (P : Measure Ω)
    (N : Ω → Counts) (B : Ω → Cell.Bits) (U : Ω → JarRows M) : Prop :=
  MarkedClocks θ P N B ∧ Measurable U ∧
  iIndepFun (fun i ω => U ω i) P ∧ (∀ i, HasLaw (fun ω => U ω i) μ P) ∧
  IndepFun (fun ω => (N ω,B ω)) U P

def slotLaw (M : ℕ) [NeZero M] (θ : unitInterval) (μ : Measure Mark) : Measure (Slot M) :=
  ((uniformOn (univ : Set (ZMod M))).prod (bernoulliMeasure true false θ)).prod μ

/-- All coloured clocks are independent, including the unused clocks.
Each base jump is labelled with the ringing source and its own next mark.
The full ordered sequence is independent of the total proposal count path. -/
def SplitClocks.{u} : Prop :=
  ∀ (M : ℕ) [NeZero M] (θ : unitInterval) (μ : Measure Mark) [IsProbabilityMeasure μ],
    (∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S), IsProbabilityMeasure P ∧
      ∃ (N : S → Counts) (B : S → Cell.Bits) (U : S → JarRows M), SplitInputs θ μ P N B U) ∧
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Cell.Bits) (U : S → JarRows M), SplitInputs θ μ P N B U →
        let K := total ∘ (sites M ∘ N)
        let Y := fun ω => choices (N ω) (B ω) (U ω)
        let C := fun (p : Sources M) ω => Cell.stream p.2 (N ω) (B ω) p.1.val
        (∀ p, Measurable (C p)) ∧ iIndepFun C P ∧
        (∀ p, HasIndepIncrements (fun t ω => C p ω t) P) ∧
        (∀ p, ∀ s t : Time, s ≤ t →
          HasLaw (fun ω => C p ω t - C p ω s) (poissonMeasure (Cell.intensity θ p.2 * (t-s))) P) ∧
        (∀ᵐ ω ∂P, regular (N ω) ∧ (∀ e, regular (Cell.stream e (N ω) (B ω))) ∧
          ∀ (i : ZMod M) t, ring (N ω) i.val t → ∀ e : Bool,
            (ring (Cell.stream e (N ω) (B ω)) i.val t ↔
              (Y ω (prior (sites M (N ω)) t)).1 = (i,e)) ∧
            (ring (Cell.stream e (N ω) (B ω)) i.val t →
              (Y ω (prior (sites M (N ω)) t)).2 = U ω ((i,e),leftLim (C (i,e) ω) t))) ∧
        (∀ t, ∀ᵐ ω ∂P, ∀ i, ¬ ring (N ω) i t) ∧
        Measurable K ∧ IID P (slotLaw M θ μ) Y ∧ IndepFun K Y P

end TetrominoDeposition.Ring
