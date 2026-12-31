/-
Le Chen. Distribution of the clocks and flat heights on the integer line. Book, Chapters 1, 2
and 16.
-/
module

public import TetrominoDeposition.Cell.FlatTarget
public import Mathlib.Probability.IdentDistrib

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

abbrev Heights := ℤ → Time → ℕ

/-- Translate both site indices by d without changing arrival numbers. -/
def translate (d : ℤ) (n : Counts) (b : Bits) : Counts × Bits :=
  (shift d n, fun p => b (p.1 + d, p.2))

/-- Configuration law on the coordinate σ-algebra. The two probability
spaces may be unrelated. Translation by zero includes unshifted transfer. -/
def LawTransfer.{u,v} : Prop :=
  ∀ (α : unitInterval)
    (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
  ∀ (T : Type v) [MeasurableSpace T] (Q : Measure T) [IsProbabilityMeasure Q]
    (M : T → Counts) (D : T → Bits), MarkedClocks α Q M D →
    ∀ d : ℤ,
      IdentDistrib (fun ω => translate d (N ω) (B ω)) (fun ω => (M ω,D ω)) P Q ∧
      ∀ (H : S → Heights) (G : T → Heights),
        FlatSolution P N B H → FlatSolution Q M D G →
        IdentDistrib (fun ω => (translate d (N ω) (B ω), shift d (H ω)))
          (fun ω => ((M ω,D ω), G ω)) P Q ∧
        ∀ i : ℤ, ∀ t : Time,
          variance (fun ω => (H ω (i+d) t : ℝ)) P =
          variance (fun ω => (G ω i t : ℝ)) Q

end TetrominoDeposition.Cell
