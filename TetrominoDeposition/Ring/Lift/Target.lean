/-
Le Chen. Comparison of the ring with the line, including lifted visits. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

/-- The bit on the next launch of the selected site is its sticky mark. -/
def letter (M : ℕ) [NeZero M] (n : Counts) (b : Cell.Bits) (k : ℕ) : Letter M :=
  let z := colourRanks M n b k
  (z.1, Cell.cell z.2)

/-- Chronological word of all the launches in (0,T] at representatives 0,…,M−1. -/
def word (M : ℕ) [NeZero M] (n : Counts) (b : Cell.Bits) (T : Time) : List (Letter M) :=
  (List.range (total (sites M n) T)).map (letter M n b)

/-- After the initial x, list the successive columns visited by a line route.
For one cell the predecessor offsets are the displacements. -/
def visits : ℤ → List ℤ → List ℤ
  | _, [] => []
  | x, a :: r => (x + a) :: visits (x + a) r

/-- Both events use the same sight test and strict score threshold. -/
def onRing (M : ℕ) [NeZero M] (T : Time) (v : Visit) (a : ℝ)
    (n : Counts) (b : Cell.Bits) : Prop :=
  wins (some v) 0 0 a (word M n b T)

def onLine (T : Time) (v : Visit) (a : ℝ) (n : Counts) (b : Cell.Bits) : Prop :=
  ∃ (x : ℤ) (p : List ℤ × ℤ × ℤ), p ∈ routes n (Cell.marks b) 0 T x ∧
    sight (some v) x (visits x p.1) ∧ a < (p.2.2 : ℝ)

/-- C:rc-lift. At each doubling the probability increases weakly and tends
to the line probability. At d = 0 only membership in the finite list I is
tested. Equality at the threshold fails. The comparison includes time zero, repeated
lifts and visits made at the output or at the last predecessor. -/
def Comparison.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Cell.Bits), MarkedClocks α P N B →
    ∀ (L : ℕ) [NeZero L], 3 ≤ L →
    ∀ (I : List ℤ) (T : Time) (b c d : ℝ), 0 ≤ d →
      let a := b + Cell.velocity P N (Cell.marks ∘ B) 0 * (T : ℝ)
      let E := fun k : ℕ => {ω | onRing (2^k * L) T (I,c,d) a (N ω) (B ω)}
      let F := {ω | onLine T (I,c,d) a (N ω) (B ω)}
      (∀ k, MeasurableSet (E k)) ∧ NullMeasurableSet F P ∧
        Monotone (fun k => P (E k)) ∧ Tendsto (fun k => P (E k)) atTop (𝓝 (P F)) ∧
        P {ω | onRing L T (I,c,d) a (N ω) (B ω)} ≤ P F

end TetrominoDeposition.Ring.Lift
