/-
Le Chen. Upper bounds throughout a box from its two endpoints. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.BoxOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {a p u v l ξ B N H q : ℝ} {i j x y : ℤ}

/-- The central rise and the cost of restoring the slope are each at most B. -/
lemma box_transfer (hn : good (X.N ω)) (hl : 0 ≤ l) (hw : l*((j : ℝ)-i) ≤ B)
    (hup : ∀ y ∈ Icc i j, X.score a p u y ω ≤ p*v + B/2)
    (hi : p*v - B/2 ≤ X.score a p u i ω) (hj : p*v - B/2 ≤ X.score a p u j ω)
    (hplus : X.score a p (u+l) j ω - p*v - l*ξ*p ≤ B)
    (hminus : X.score a p (u-l) i ω - p*v + l*ξ*p ≤ B) :
    ∀ y ∈ Icc i j, X.score a p (u+l) y ω - p*v - l*ξ*p ≤ 3*B ∧
      X.score a p (u-l) y ω - p*v + l*ξ*p ≤ 3*B := by
  intro y hy
  have hiy : (i : ℝ) ≤ y := Int.cast_le.mpr hy.1
  have hyj : (y : ℝ) ≤ j := Int.cast_le.mpr hy.2
  have hr : l*((j : ℝ)-y) ≤ B :=
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hiy) hl).trans hw
  have hs : l*((y : ℝ)-i) ≤ B :=
    (mul_le_mul_of_nonneg_left (sub_le_sub hyj le_rfl) hl).trans hw
  constructor
  · linarith only [score_transfer_right hn a p u hl hy.2,hr,hj,hplus,hup y hy]
  · linarith only [score_transfer_left hn a p u hl hy.1,hs,hi,hminus,hup y hy]

/-- A box of diameter at most N times H/l, with the common central speed. -/
lemma box_transfer_scaled (hn : good (X.N ω)) (hl : 0 < l) (hw : (j : ℝ)-i ≤ N*(H/l))
    (hup : ∀ y ∈ Icc i j, X.score a p u y ω ≤ p*X.speed u + N*H/2)
    (hi : p*X.speed u - N*H/2 ≤ X.score a p u i ω)
    (hj : p*X.speed u - N*H/2 ≤ X.score a p u j ω)
    (hplus : X.score a p (u+l) j ω - p*X.speed u - l*ξ*p ≤ N*H)
    (hminus : X.score a p (u-l) i ω - p*X.speed u + l*ξ*p ≤ N*H) :
    ∀ y ∈ Icc i j, X.score a p (u+l) y ω - p*X.speed u - l*ξ*p ≤ 3*N*H ∧
      X.score a p (u-l) y ω - p*X.speed u + l*ξ*p ≤ 3*N*H := by
  have hb : l*((j : ℝ)-i) ≤ N*H := by
    rw [mul_comm,← le_div_iff₀ hl,mul_div_assoc]
    exact hw
  simpa only [mul_assoc] using box_transfer hn hl.le hb hup hi hj hplus hminus

lemma HasScore.box_penalty (h : X.HasScore a p u x y ω q)
    (hn : good (X.N ω)) (hd : Cell.exactDepth (X.N ω))
    (hb : X.score a p (u+l) y ω - p*v - l*ξ*p ≤ B ∧
      X.score a p (u-l) y ω - p*v + l*ξ*p ≤ B) :
    q - p*v + l*|(x : ℝ)-y-ξ*p| ≤ B :=
  (h.penalty hn hd l v ξ).trans (max_le hb.1 hb.2)

end Diagram

end TetrominoDeposition.Ages
