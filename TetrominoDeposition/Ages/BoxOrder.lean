/-
Le Chen. Spatial comparison of two incoming slopes on a common slab. Book, Chapter 14. Uses
planar exchange in Cell.flow_order.
-/
module

public import TetrominoDeposition.Ages.SlabSuffix
public import TetrominoDeposition.Cell.CompareFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages

open Graphical Cell

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {u v l : ℝ} {i j y : ℤ}

/-- Restoring the affine term gives the physical flow up to scaling and drift. -/
lemma score_affine (hn : good (X.N ω)) (a p u : ℝ) (y : ℤ) :
    X.score a p u y ω + u * y =
      X.d * flow realStep (X.N ω) (marks (X.B ω)) (X.slab a p).val.1
        (fun x => u / X.d * (x : ℝ)) (X.slab a p).val.2 y - X.drift * p := by
  rw [score,lineScore,incoming_eq,
    (tilted_incoming (b := marks (X.B ω)) (y := y) hn (X.slab a p).property (u / X.d)).csSup_eq,
    mul_sub,← mul_assoc,mul_div_cancel₀ _ X.d_pos.ne']
  ring

lemma score_order (hn : good (X.N ω)) (a p : ℝ) (huv : u ≤ v) :
    Monotone fun y : ℤ =>
      (X.score a p v y ω + v*y) - (X.score a p u y ω + u*y) := by
  let f (w : ℝ) (x : ℤ) := w / X.d * (x : ℝ)
  have hm : Monotone (f v - f u) := by
    intro x y hxy
    simp only [Pi.sub_apply,f,← sub_mul]
    exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr hxy)
      (sub_nonneg.mpr (div_le_div_of_nonneg_right huv X.d_pos.le))
  intro x y hxy
  have h := flow_order hn hm (marks (X.B ω)) (X.slab a p).property hxy
  simp only [Pi.sub_apply,f] at h
  simp only [score_affine hn,sub_sub_sub_cancel_right,← mul_sub]
  exact mul_le_mul_of_nonneg_left h X.d_pos.le

lemma score_transfer_right (hn : good (X.N ω)) (a p u : ℝ) (hl : 0 ≤ l) (hy : y ≤ j) :
    X.score a p (u+l) y ω ≤ X.score a p (u+l) j ω +
      (X.score a p u y ω - X.score a p u j ω) + l*((j : ℝ)-y) := by
  have h := score_order hn a p (show u ≤ u+l from le_add_of_nonneg_right hl) hy
  linarith only [h]

lemma score_transfer_left (hn : good (X.N ω)) (a p u : ℝ) (hl : 0 ≤ l) (hy : i ≤ y) :
    X.score a p (u-l) y ω ≤ X.score a p (u-l) i ω +
      (X.score a p u y ω - X.score a p u i ω) + l*((y : ℝ)-i) := by
  have h := score_order hn a p (sub_le_self u hl) hy
  linarith only [h]

end Diagram

end TetrominoDeposition.Ages
