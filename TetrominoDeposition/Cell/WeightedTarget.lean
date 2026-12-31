/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.WindowTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Maximum over a block of b consecutive sites, with fallback zero for b = 0. -/
def sitePeak (b : ℕ) (f : ℕ → ℝ) : ℝ :=
  if hb : 0 < b then (Finset.range b).sup' (show (Finset.range b).Nonempty from ⟨0, Finset.mem_range.mpr hb⟩) f else 0

/-- Maximum depth over the sites 0,...,b−1 for the full catalogue search. -/
def peakDepth (n : Counts) (side : EndFixed) (b T : ℕ) : ℕ :=
  (Finset.range b).sup fun j => extent (seek side n outputs inputs 0 T j)

/-- Natural division implements the floor in R = 1 + ⌊TZ/b⌋. -/
def blockRadius (n : Counts) (side : EndFixed) (b T : ℕ) : ℕ :=
  1 + 4 * peakDepth n side b T / b

variable {Ω : Type*} [MeasurableSpace Ω]

/-- With θ the book's λ, the weight is (2R+1) exp(λY/T). -/
def blockWeight (N : Ω → Counts) (B : Ω → Marks) (side : EndFixed)
    (u θ : ℝ) (b T : ℕ) (ω : Ω) : ℝ :=
  let Y := sitePeak b fun j => scoreFromZero N B side u j T ω
  (2 * (blockRadius (N ω) side b T : ℝ) + 1) * Real.exp (θ * Y / T)

/-- E:weighted-block for all sufficiently large integer durations, followed by
E:speed-deviation for every real duration at least one. Positive interacting
mass is required. The speed is that of the chosen direction. -/
def WeightedDeviation.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < μ {g | interacting g} →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Marks), Inputs μ P N B → ∀ (side : EndFixed) (u : ℝ),
      let v := lineSpeed P N B side u
      (∀ η : ℝ, 0 < η → ∃ δ θ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < θ ∧
        ∀ᶠ T : ℕ in atTop,
          let b := ⌊δ*T⌋₊
          let W := blockWeight N B side u θ b T
          0 < T ∧ 0 < b ∧ δ*T/2 ≤ (b : ℝ) ∧ Integrable W P ∧
            (∫ ω, W ω ∂P) < Real.exp (θ * (v+2*η))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ z (t : Time), 1 ≤ t →
          P.real {ω | ε < |scoreFromZero N B side u z t ω / (t : ℝ) - v|} ≤
            C * Real.exp (-c * (t : ℝ))

end TetrominoDeposition.Cell
