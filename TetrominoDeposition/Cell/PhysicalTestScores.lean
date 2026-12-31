/-
Le Chen. Three tests at zero slope in physical units. Book, Chapters 14, 15 and 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalTestBase
public import TetrominoDeposition.Cell.EvenVelocity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Ages Shells.Variables

namespace PhysicalTest

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (X : Diagram Ω)

lemma centered (t : Time) (u : ℝ) (y : ℤ) (ω : Ω) :
    X.score 0 (duration X t) (X.d*u) y ω - duration X t * X.speed 0 =
      X.d * (S X u y t ω - (t:ℝ)*speedV X 0) := by
  unfold Diagram.score
  rw [first_window, mul_div_cancel_left₀ _ X.d_pos.ne', sub_sub, center, mul_sub]
  rfl

lemma flat (t : Time) (y : ℤ) (ω : Ω) :
    X.score 0 (duration X t) 0 y ω - duration X t * X.speed 0 =
      X.d * (S X 0 y t ω - (t:ℝ)*speedV X 0) := by
  simpa only [mul_zero] using centered X t 0 y ω

lemma pair (t : Time) (h : ℝ) (ω : Ω) :
    X.score 0 (duration X t) (0 + X.d*h) 0 ω +
        X.score 0 (duration X t) (0 - X.d*h) 0 ω - 2 * duration X t * X.speed 0 =
      X.d * (S X h 0 t ω + S X (-h) 0 t ω - 2*(t:ℝ)*speedV X 0) := by
  rw [zero_add, zero_sub, ← mul_neg]
  linarith only [centered X t h 0 ω, centered X t (-h) 0 ω]

lemma bend (t : Time) (h : ℝ) :
    duration X t * X.curvature 0 (X.d*h/4) =
      X.d * ((t:ℝ) * kappa (speedV X) (h/4)) := by
  unfold Diagram.curvature Diagram.speed kappa speedV
  have hd := X.d_pos
  have hh : X.d * h / 4 / X.d = h/4 := by field_simp
  rw [zero_add, zero_sub, neg_div, hh, zero_div, cell_even X.clocks]
  unfold duration
  rw [← d_sq X]
  field_simp
  ring

end PhysicalTest

end TetrominoDeposition.Cell
