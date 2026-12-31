/-
Le Chen. Panel and piece counts with the rounding inequalities. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Miss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Cluster

/-- The controls needed for one mesh of pieces, each consisting of n panels. -/
structure Scheme (T θ κ δ c d : ℝ) (N n : ℕ) (r : ℝ) : Prop where
  panels : 0 < n
  pos : 0 < r
  fill : N*(n*r) = T
  fit : 4*(n*r) ≤ T^(1-θ)
  duration : T^(1-κ) ≤ r
  width : T^(-δ)*(T/r) ≤ d
  budget : T^(θ/2) ≤ c^2*n
  count : (N:ℝ) ≤ 10*n

variable {M T θ : ℝ} {N n : ℕ}

lemma counts (hm : 2 ≤ M) :
    ∃ N n : ℕ, 0 < n ∧ 4*M ≤ N ∧ (N:ℝ) ≤ 10*n ∧ M ≤ 2*n ∧
      (N:ℝ)*n ≤ 5*M^2 := by
  have h₀ : 0 < M := by linarith
  have hl : M ≤ 2*(⌊M⌋₊:ℝ) := by linarith only [hm,Nat.lt_floor_add_one M]
  have hu : (⌈4*M⌉₊:ℝ) ≤ 5*M := by
    linarith only [hm,Nat.ceil_lt_add_one (show 0 ≤ 4*M by positivity)]
  refine ⟨⌈4*M⌉₊,⌊M⌋₊,Nat.le_floor (by rw [Nat.cast_one]; linarith),
    Nat.le_ceil _,by linarith only [hl,hu],hl,?_⟩
  rw [sq,← mul_assoc]
  exact mul_le_mul hu (Nat.floor_le h₀.le) (Nat.cast_nonneg _) (by positivity)

lemma fill (hT : 0 < T) (hn : 0 < n) (hN : 4*T^θ ≤ N) :
    ∃ r : ℝ, 0 < r ∧ N*(n*r) = T ∧ T/r = (N:ℝ)*n ∧ 4*(n*r) ≤ T^(1-θ) := by
  have h₀ := Real.rpow_pos_of_pos hT θ
  have hp : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let r := T/((N:ℝ)*n)
  have hr : 0 < r := div_pos hT (mul_pos hp hn')
  have he : (N:ℝ)*(n*r) = T := by
    rw [← mul_assoc]
    exact mul_div_cancel₀ _ (mul_pos hp hn').ne'
  refine ⟨r,hr,he,div_div_cancel₀ hT.ne',?_⟩
  rw [Real.rpow_sub hT,Real.rpow_one,le_div_iff₀ h₀]
  linarith only [he,mul_le_mul_of_nonneg_right hN (mul_pos hn' hr).le]

end Cluster

end TetrominoDeposition.Shells.Selected
