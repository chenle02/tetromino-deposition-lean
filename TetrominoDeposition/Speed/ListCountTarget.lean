module
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
noncomputable section
open Finset
namespace TetrominoDeposition.Speed

/-- Follow z by centres ρ·c in ρℤ, starting at 0: keep the centre while the
distance is at most ρ, otherwise round to the nearest centre. -/
def follow (ρ : ℝ) (z : ℕ → ℝ) : ℕ → ℤ
  | 0 => 0
  | i + 1 =>
    if ρ < |z (i + 1) - ρ * follow ρ z i| then round (z (i + 1) / ρ) else follow ρ z i

/-- The centres stay within ρ of the sequence, and the lists followed from
sequences of total variation at most V over k sites number at most
exp(C (1 + V) log(2 + k + V)), with C depending on ρ only. -/
def ListCount : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧
    (∀ z : ℕ → ℝ, z 0 = 0 → ∀ i, |z i - ρ * follow ρ z i| ≤ ρ) ∧
    ∀ (k : ℕ) (V : ℝ), 0 ≤ V →
      let S : Set (Fin k → ℤ) := {c | ∃ z : ℕ → ℝ, z 0 = 0 ∧
        (∑ i ∈ range (k - 1), |z (i + 1) - z i|) ≤ V ∧ ∀ i : Fin k, c i = follow ρ z i}
      S.Finite ∧ (S.ncard : ℝ) ≤ Real.exp (C * (1 + V) * Real.log (2 + k + V))

end TetrominoDeposition.Speed
