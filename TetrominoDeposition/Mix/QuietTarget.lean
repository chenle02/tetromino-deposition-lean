/-
Le Chen. Statement only: quiet pairs of sites are easy to find. In a time window of at
most one sticky unit, some pair of neighbours among L sites has no sticky launch, outside a
probability exponentially small in L. A box with such ends is crossed by no search.
-/
module

public import TetrominoDeposition.Mix.SlabPrice
public import TetrominoDeposition.Cell.WindowSpacingTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

universe v

/-- The launches in the window (s,t] of the box of H sites from a on, latest first. -/
def windowLaunches (a : ℤ) (H : ℕ) [NeZero H] (n : Counts) (B : Bits) (s t : Time) : List Launch :=
  (windowWord a H n B s t).map (decode a)

/-- **Quiet ends**, for every fraction: outside probability C e^(-c L) one of the pairs (m,m+1)
with d ≤ m < d+L is quiet in the window. The large box and the place d are arbitrary. -/
def QuietEnds : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits),
    MarkedClocks α P N B → ∀ (a : ℤ) (H : ℕ) [NeZero H] (s t : Time), s ≤ t →
      (α:ℝ)*((t:ℝ)-s) ≤ 1 → ∀ (d : ℤ) (L : ℕ),
        P.real {ω | ∀ m : ℤ, d ≤ m → m < d+L →
          ¬ Quiet m (windowLaunches a H (N ω) (B ω) s t)} ≤ C*Real.exp (-(c*L))

end TetrominoDeposition.Mix
