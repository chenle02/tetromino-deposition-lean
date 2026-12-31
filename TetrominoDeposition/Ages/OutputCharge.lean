/-
Le Chen. Subtract both endpoint changes from the variation. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.OutputVariation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

def badCharge (u T z : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  X.changedVariation u T z N ω - X.changedScore u T z 0 ω - X.changedScore u T z N ω

lemma badCharge_integrable (h : LineInput.{v}) (u T z : ℝ) (N : ℕ) :
    Integrable (X.badCharge u T z N) X.law :=
  ((X.changed_variation h u T z N).1.sub (X.changed_score h u T z 0).1).sub
    (X.changed_score h u T z N).1

private lemma charge_sum (f : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, |f (i+1) - f i|) + |f 0| + |f N| ≤
      2 * ∑ i ∈ Finset.range (N+1), |f i| := by
  induction N with
  | zero => simp [two_mul]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ _ (n+1)]
    linarith only [ih,abs_sub (f (n+1)) (f n)]

lemma badCharge_le (u T z : ℝ) (N : ℕ) (ω : Ω) :
    X.badCharge u T z N ω ≤ 2 * ∑ i ∈ Finset.range (N+1), |X.changedScore u T z i ω| := by
  have h := charge_sum (fun i => X.changedScore u T z i ω) N
  rw [Nat.cast_zero] at h
  refine le_trans ?_ h
  unfold badCharge changedVariation
  linarith only [neg_le_abs (X.changedScore u T z 0 ω),neg_le_abs (X.changedScore u T z N ω)]

end TetrominoDeposition.Ages.Diagram
