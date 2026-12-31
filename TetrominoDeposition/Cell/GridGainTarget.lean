/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.WindowGainTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

def sliceWidth (T : Time) : Time := T / (⌈(T:ℝ)⌉₊ : Time)

def sliceEnd (T : Time) (i : ℕ) : Time := i * sliceWidth T

/-- Silent pairs just outside an interval containing j.
Bound the total number of launches inside. -/
def sheltered (n : Counts) (s t : Time) (j : ℤ) (m : ℕ) : Prop :=
  ∃ a b : ℤ, a ≤ j ∧ j ≤ b ∧
    n (a-2) t = n (a-2) s ∧ n (a-1) t = n (a-1) s ∧
    n (b+1) t = n (b+1) s ∧ n (b+2) t = n (b+2) s ∧
    (∑ i ∈ Finset.Icc a b, (n i t - n i s)) ≤ m

def smallWindows (n : Counts) (T : Time) (r m : ℕ) : Prop :=
  ∀ i : ℕ, i < ⌈(T:ℝ)⌉₊ → ∀ j : ℤ, |j| ≤ r →
    sheltered n (sliceEnd T i) (sliceEnd T (i+1)) j m

def nearChange (y : ℤ) (u : ℝ) (r : ℕ) (H : List Letter) : Prop :=
  ∃ A z D, H = A ++ z::D ∧ turns y u A z D ∧ |z.1| ≤ r

/-- Leave δ to pay after subtracting the ordinary maximum. -/
def margin (y : ℤ) (u b δ : ℝ) (X : List Launch) : Prop :=
  priceRange y u b X ∧
    priced y u b (keepOrdinary X) + δ ≤ suffixHeight u X 0 + 1

def netGain (y : ℤ) (u b δ : ℝ) (X : List Launch) : Prop :=
  priced y u b (keepOrdinary X) + δ ≤ priced (y+1) u b (lineWord (runPair y u b) X)

end Competition

open Competition

/-- One gain for the whole time interval. A uniform size bound
in every slice and localization of the change suffice. There is
no loss proportional to the number of slices. -/
def GridGain.{v} : Prop :=
  ∀ T : Time, 2 ≤ T →
    (1 / 2 : ℝ) ≤ (sliceWidth T : ℝ) ∧ sliceWidth T ≤ 1 ∧
    ∀ (d : ℤ) (L : ℕ) [NeZero L] (α : unitInterval) (Ω : Type v)
      [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
      ∀ (y : ℤ), 1 ≤ y → ∀ (u b δ : ℝ) (r m : ℕ),
        let X := fun ω => supplied d L (N ω) (B ω) T
        let E := {ω | margin y u b δ (X ω) ∧
          nearChange y u r (keepOrdinary (X ω)) ∧ smallWindows (N ω) T r m}
        let G := {ω | netGain y u b δ (X ω)}
        MeasurableSet E ∧ MeasurableSet G ∧
          pairFactor α (sliceWidth T) m * P.real E ≤ P.real G

/-- Uniform control for any fixed linear spatial radius. The
constants depend only on its coefficient and the error power.
The size budget is chosen before the probability space. -/
def GridControl.{v} : Prop :=
  ∀ A M : ℝ, 0 < A → 0 < M →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ T : Time, 2 ≤ T →
      let l := Real.log (2+(T:ℝ))
      ∃ m : ℕ, (m:ℝ) ≤ C*l ∧
        (∀ α : unitInterval, c * (α:ℝ) / l^2 ≤ pairFactor α (sliceWidth T) m) ∧
        ∀ r : ℕ, (r:ℝ) ≤ A*T →
        ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          P.real {ω | ¬ smallWindows (N ω) T r m} ≤ C * (T:ℝ)^(-M)

/-- Finite-input comparison across the grid, with high probability
of the component size bound on the line. The spatial location of
the first change is still restricted in the comparison. -/
def GridComparison.{v} : Prop := GridGain.{v} ∧ GridControl.{v}

end TetrominoDeposition.Cell
