/-
Le Chen. The scores before and after the clocks of one slab are changed. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateReturnTarget
public import TetrominoDeposition.Cell.SlabTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply Slab

universe u

namespace Slab

/-- The clocks (n',B') are those of (n,B) outside the sites within w of x on the
times (a, a + ℓ]. A launch in the changed part is never at the time of an old
launch. -/
def Changed (n n' : Counts) (B B' : Bits) (a ℓ : Time) (x : ℤ) (w : ℕ) : Prop :=
  (∃ y : ClockField, fieldOf n' B' =
    BoxRedraw.redraw {z | |z - x| ≤ (w:ℤ)} a (a + ℓ) (fieldOf n B) y) ∧
  ∀ τ ∈ Ioc a (a + ℓ), ∀ z : ℤ, |z - x| ≤ (w:ℤ) → ring n' z τ → ∀ z' : ℤ, ¬ ring n z' τ

end Slab

/-- One slab j of a nearly best continuation from (s₁,i) is changed. The new
clocks have the return and no single gain of 3bℓ. Then the score from i rises by
at least 0.999bℓ, no score rises by more than 4bℓ, and the scores from sites
farther than D R from i do not change. Here L is A_len, and it comes after the
constants of the region. -/
def SlabGain : Prop :=
  ∀ C₃ C₅ : ℝ, 1 ≤ C₃ → 1 ≤ C₅ → ∃ L₀ D : ℝ, 1 ≤ L₀ ∧ 1 ≤ D ∧
    ∀ L C₄ : ℝ, L₀ ≤ L → D ≤ C₄ →
    ∀ (n n' : Counts) (B B' : Bits), good n → good n' →
    ∀ (h b v : ℝ) (w ℓ k j : ℕ), 1 ≤ h → 0 < b → b ≤ 1/2 → 0 ≤ v → 1 ≤ ℓ → j < k →
      (w:ℝ) + 1 ≤ h → L * h ≤ b * ℓ → b * ℓ ≤ 2 * L * h →
    let R : Time := ((k * ℓ : ℕ) : Time) + (3 * h + 5).toNNReal
    ∀ s s₁ : Time, R ≤ s → s₁ ≤ s → (s:ℝ) ≤ s₁ + (3 * h + 5) →
    ∀ (i : ℤ) (x q : ℕ → ℤ) (W : Set ClockField),
      let a := level s₁ ℓ (j+1)
      Smooth n B s R i (C₄ * R) h C₅ → Chain n B s₁ ℓ k h i x q →
      ConnectedSlab n B v a ℓ (x j) (w+1) (b / (10^5 * (1+v))) C₃ →
      |(x (j+1) : ℝ) - x j| ≤ b / 10^5 * ℓ → (q j : ℝ) ≤ (v + b / 10^5) * ℓ →
      Quiet n a → Quiet n' a → Changed n n' B B' a ℓ (x j) w →
      Wins W v a ℓ (x j) w b → fieldOf n' B' ∈ W →
        rest n (marks B) s₁ i + 0.999 * b * ℓ ≤ rest n' (marks B') s₁ i ∧
        ∀ z : ℤ, rest n' (marks B') s₁ z ≤ rest n (marks B) s₁ z + 4 * b * ℓ ∧
          (D * R < |(z:ℝ) - i| → rest n' (marks B') s₁ z = rest n (marks B) s₁ z)

/-- The slab at the counted site, with s₁ = s, and the comparison of scores give
the input of the count away from the cut. -/
def LateReplacementSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → SlabWinner.{u} α → SlabGain → LateReplacement.{u} α

end TetrominoDeposition.Cell
