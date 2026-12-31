/-
Le Chen. G2 for T:line-variance. The rings use the actual marked clocks of the line on the
centered representatives. Fixed-time consequence of L:clock-coupling, Book, Chapter 5.
Statement only.
-/
module

public import TetrominoDeposition.LineVariance.LineModelTarget
public import TetrominoDeposition.Ring.SplitTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Function

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

/-- The representative in [−⌊(L−1)/2⌋, ⌊L/2⌋]. For even L the antipode is positive. -/
def centerRep (L : ℕ) [NeZero L] (i : ZMod L) : ℤ :=
  let c := (L - 1) / 2
  ((i + (c : ZMod L)).val : ℤ) - (c : ℤ)

/-- Use the line clock at the chosen representative of each residue. -/
def centeredClocks (L : ℕ) [NeZero L] (n : Counts) : SiteCounts L :=
  fun i => n (centerRep L i)

/-- Rank the jumps in chronological order. Read the mark at the jumping
site with its own zero-based ordinal among jumps there. -/
def centeredStream (L : ℕ) [NeZero L] (n : Counts) (b : Marks) (k : ℕ) : Letter L :=
  let a := anchor (centeredClocks L n)
  (a k, readRow (fun j => centerRep L (a j)) b k)

/-- Flat start, all launches through time t, observation at residue zero. -/
def coupledHeight (L : ℕ) [NeZero L] (n : Counts) (b : Marks) (t : Time) : ℝ :=
  height (centeredStream L n b) (total (centeredClocks L n) t) 0

/-- The global rank of each jump reads exactly the corresponding line mark. -/
def CenteredRanks : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (n : Counts), regular n → ∀ (b : Marks)
    (i : ZMod L) (s : Time), ring n (centerRep L i) s →
      centeredStream L n b (prior (centeredClocks L n) s) =
        (i, b (centerRep L i, leftLim (n (centerRep L i)) s))

/-- The count is independent of the entire ordered stream. -/
def CenteredLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Mark) (P : Measure Ω)
    (N : Ω → Counts) (B : Ω → Marks) (L : ℕ) [NeZero L] (t : Time) : Prop :=
  let K := fun ω => total (centeredClocks L (N ω)) t
  let Z := fun ω => centeredStream L (N ω) (B ω)
  Measurable K ∧ HasLaw K (poissonMeasure (L * t)) P ∧
    IID P (letterLaw L μ) Z ∧ IndepFun K Z P

/-- G2. At every fixed time, almost every line sample agrees at the origin
with all sufficiently large rings constructed on that very sample. -/
def CenteredCoupling.{u} : Prop :=
  CenteredRanks ∧
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B → ∀ t : Time,
      (∀ (L : ℕ) [NeZero L], 9 ≤ L → CenteredLaw μ P N B L t) ∧
      ∀ᵐ ω ∂P, ∀ᶠ i : ℕ in atTop,
        coupledHeight (i + 9) (N ω) (B ω) t = (lineHeight (N ω) (B ω) t 0 : ℝ)

end TetrominoDeposition.LineVariance
