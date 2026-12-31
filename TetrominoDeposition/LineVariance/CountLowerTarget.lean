/-
Le Chen. A2 for T:line-variance, statement only. Reverse insertion at fixed count, adapting
Chapter 12.
-/
module

public import TetrominoDeposition.LineVariance.PoissonVarianceTarget
public import TetrominoDeposition.LineVariance.SuffixTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

/-- Fix every letter of the suffix v. The gain d already averages the j
earlier letters. Take the mean and variance over the inserted letter only.
M counts candidate anchor residues, independently of the mark. -/
def SuffixVarianceLower : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ (j : ℕ) (v : List (Letter L)),
      let d := insertionGain L μ j v
      let M : ℝ := (suffixAnchors v).card
      let m := ∫ a, d a ∂letterLaw L μ
      1 / (L : ℝ) ≤ m ∧
      (∀ a : Letter L, a.1 ∉ suffixAnchors v → d a = 0) ∧
      ((L : ℝ) / M - 1) * m ^ 2 ≤ variance d (letterLaw L μ) ∧
      1 / ((L : ℝ) * M) - 1 / (L : ℝ) ^ 2 ≤ variance d (letterLaw L μ)

/-- Average the centered letter variance over a chronological suffix of
length k. The prefix length j is arbitrary. -/
def RankVarianceLower : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ j k : ℕ,
      1 / ((L : ℝ) * (4 + 32 * (k : ℝ) / L)) - 1 / (L : ℝ) ^ 2 ≤
        avg L μ k (fun v => variance (insertionGain L μ j v) (letterLaw L μ))

/-- At n IID launches from flat, centering costs n/L² in the lower bound. -/
def CountVarianceLower : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ n : ℕ, Real.log (1 + 8 * (n : ℝ) / L) / 32 - (n : ℝ) / (L : ℝ) ^ 2 ≤
      countVariance L μ n

/-- The average of the conditional variance already gives the lower bound.
The error terms come from the random count and from centering, respectively. -/
def PoissonLower : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ t : Time,
      let Q := poissonMeasure (L * t)
      let b := Real.log (1 + 8 * (t : ℝ)) / 32 - Real.sqrt ((t : ℝ) / L) / 4 - (t : ℝ) / L
      Integrable (countVariance L μ) Q ∧ MemLp (expectedHeight L μ) 2 Q ∧
      b ≤ (∫ n, countVariance L μ n ∂Q) ∧ b ≤ poissonVariance L μ t

/-- The line estimate before weakening the logarithm to the book constant. -/
def LineLogLimit.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B → ∀ t : Time,
      Real.log (1 + 8 * (t : ℝ)) / 32 ≤
        variance (fun ω => ((flow raise (N ω) (B ω) 0 0 t 0 : ℕ) : ℝ)) P

/-- The lower inequality of E:line-variance at every physical time. -/
def LineVarianceLower.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B → ∀ t : Time,
      Real.log (1 + (t : ℝ)) / 146 ≤
        variance (fun ω => ((flow raise (N ω) (B ω) 0 0 t 0 : ℕ) : ℝ)) P

/-- A2. Only the two statements on the line require G3. -/
structure CountLowerBounds.{u} : Prop where
  suffix : SuffixVarianceLower
  rank : RankVarianceLower
  count : CountVarianceLower
  poisson : PoissonLower
  limit (transfer : PoissonVarianceTransfer.{u}) : LineLogLimit.{u}
  line (transfer : PoissonVarianceTransfer.{u}) : LineVarianceLower.{u}

end TetrominoDeposition.LineVariance
