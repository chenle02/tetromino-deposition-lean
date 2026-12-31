/-
Le Chen. T:goe-flat, statement only: the global bounds at real cuts, part 3 of
L:goe-lattice. On one event, for all cuts in a slab at least η apart and all pairs of sites
with one site near the centre: an upper bound with the cost of the displacement, and a lower
bound on the vertical entry. Book, Chapter 18 (E:goe-lattice-1).
-/
module

public import TetrominoDeposition.Goe.CompactTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Goe

open Cell (AxisZ)

universe u

/-- min{|d|², n^(1/3)|d|}, the cost of the displacement d in scaled units. -/
def farCost (n d : ℝ) : ℝ := min (|d| ^ 2) (n ^ (1 / 3 : ℝ) * |d|)

/-- First line of E:goe-lattice-1 on the scaled slab [a,a+T] with centre z. The bound is asked of
the reward of every path, so a missing entry satisfies it, with no value given to that entry.
Only the nearer of the two sites has to be near the centre. -/
def UpperBounds (X : AxisZ) (c n a T η M z A b : ℝ) : Prop :=
  ∀ s t : ℝ, a ≤ s → t ≤ a + T → η ≤ t - s → ∀ i j : ℤ,
    min |i / n ^ (2 / 3 : ℝ) - z| |j / n ^ (2 / 3 : ℝ) - z| ≤ M →
      ∀ r ∈ cutRewards X (n * s) (n * t) i j, (r - c * n * (t - s)) / n ^ (1 / 3 : ℝ) ≤
        A - b * farCost n (j / n ^ (2 / 3 : ℝ) - i / n ^ (2 / 3 : ℝ))

/-- Second line of E:goe-lattice-1. The vertical entry is there, and it is at least -A. -/
def LowerBounds (X : AxisZ) (c n a T η M z A : ℝ) : Prop :=
  ∀ s t : ℝ, a ≤ s → t ≤ a + T → η ≤ t - s → ∀ j : ℤ,
    |j / n ^ (2 / 3 : ℝ) - z| ≤ M →
      IsGreatest (cutRewards X (n * s) (n * t) j j) (cutReward X (n * s) (n * t) j j) ∧
        -A ≤ rescaledReward X c n s t j j

/-- **Global bounds at real cuts**, L:goe-lattice, part 3. The constants are chosen before n, the
time origin a, the centre z and u. -/
def LatticeTarget : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ v : ℝ → ℝ, Mix.PhysicalSpeed.{u} α v →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
    ∀ η T M : ℝ, 0 < η → η ≤ T → 0 ≤ M →
      ∃ (b C n₀ : ℝ) (k : ℕ), 0 < b ∧ 0 < C ∧ 0 < n₀ ∧ 0 < k ∧
        ∀ n : ℝ, n₀ ≤ n → ∀ a z u : ℝ, 1 ≤ u →
          (P.prod P).real {ω |
            ¬ (UpperBounds (wholeAxis N B ω) (v 0) n a T η M z (C * (1 + u) ^ k) b ∧
              LowerBounds (wholeAxis N B ω) (v 0) n a T η M z (C * (1 + u) ^ k))} ≤
            C * Real.exp (-u)

end TetrominoDeposition.Goe
