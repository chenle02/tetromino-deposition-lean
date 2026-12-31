/-
Le Chen. Finite splitting of rate-one counts by the arrival bits. Book, Chapters 1, 2, 8 and
16.
-/
module

public import TetrominoDeposition.Cell.FlatTarget
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The k-th bit describes launch k+1. An interval of n successive
arrivals starts after the first l launches. True is E and false is S. -/
def hits (b : ℕ → Bool) (l n : ℕ) :=
  ((Finset.range n).filter fun k => b (l+k) = true).card

def splitCount (b : ℕ → Bool) (l n : ℕ) : ℕ × ℕ :=
  (hits b l n, n - hits b l n)

def fraction (α : unitInterval) : ℝ≥0 := ⟨α.val,α.property.1⟩

def pairLaw (α : unitInterval) (r : Time) : Measure (ℕ × ℕ) :=
  (poissonMeasure (fraction α * r)).prod (poissonMeasure ((1-fraction α) * r))

/-- Blocks can depend on the entire vector of total counts. For every
possible count vector the sets of arrival indices must be disjoint. -/
def BlockSplit.{u} : Prop :=
  ∀ (ι : Type) [Fintype ι] (α : unitInterval) (r : ι → Time)
    (base : (ι → ℕ) → ι → ℕ),
    (∀ n, Pairwise fun i j => Disjoint (Finset.Ico (base n i) (base n i + n i))
      (Finset.Ico (base n j) (base n j + n j))) →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ι → ℕ) (B : Ω → ℕ → Bool),
    Measurable Z → iIndepFun (fun i ω => Z ω i) P →
    (∀ i, HasLaw (fun ω => Z ω i) (poissonMeasure (r i)) P) →
    Measurable B → iIndepFun (fun k ω => B ω k) P →
    (∀ k, HasLaw (fun ω => B ω k) (bernoulliMeasure true false α) P) →
    IndepFun Z B P →
    HasLaw (fun ω i => splitCount (B ω) (base (Z ω) i) (Z ω i))
      (Measure.pi fun i => pairLaw α (r i)) P

/-- Two cumulative counts at a site, read from the original bit stream. -/
def splitAt (n : Counts) (b : Bits) (i : ℤ) (t : Time) :=
  splitCount (fun k => b (i,k)) 0 (n i t)

/-- At a fixed site on any deterministic finite time grid starting
at zero, all bins have independent E and S counts of the specified
rates, including zero-length bins and zero intensities. -/
def FiniteSplit.{u} : Prop :=
  BlockSplit.{u} ∧
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
    ∀ (i : ℤ) (m : ℕ) (t : Fin (m+1) → Time), Monotone t → t 0 = 0 →
      HasLaw (fun ω (k : Fin m) =>
        splitAt (N ω) (B ω) i (t k.succ) - splitAt (N ω) (B ω) i (t k.castSucc))
        (Measure.pi fun k : Fin m => pairLaw α (t k.succ - t k.castSucc)) P

end TetrominoDeposition.Cell
