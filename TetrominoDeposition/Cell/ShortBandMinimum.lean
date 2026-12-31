/-
Le Chen. Extending the slope interval and controlling one more tracking step. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.ShortBandCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Classical

variable {v : ℝ → ℝ} {a l V h X θ b g r e x y z p Z d m : ℝ}

lemma short_minimum (hv : ConvexOn ℝ univ v) (hV : 1 < V)
    (hl : 0 < l) (hh : 0 < h) (hθ : 0 < θ) (hu : θ ≤ 1/13)
    (hr : 12*θ*l*r ≤ h) (hm : |m| ≤ V-1)
    (hmin : objective v l X m = bestValue v V l X)
    (hd : sSup (nearSlopes v V l X h)-sInf (nearSlopes v V l X h) ≤ r)
    (hy : |y-m| ≤ r) (hy' : y ∈ Icc (-V) V)
    (hz : |Z-θ*X| ≤ 3*θ*l) (ht : lowerTest v θ l h y p Z) :
    bestValue v V l X - h ≤ bestValue v V ((1-θ)*l) (X-Z)+p := by
  have ha : 0 < V := by linarith
  obtain ⟨x,hx,he,_⟩ := best_point hv ha ((1-θ)*l) (X-Z)
  have h₁ := loss_nonneg hv ha l X hx
  have h₂ := short_distance hv hV hl hh hm hmin hd hy hx
  have h₃ := shift_penalty hh h₁ h₂ hz hl hθ hr
  have h₄ := mul_nonneg (show 0 ≤ 3/4-θ by linarith) h₁
  have h₅ := mul_le_mul_of_nonneg_left (best_le hv ha l X hy') hθ.le
  have h₆ := mul_nonneg (show 0 ≤ 1/2-θ by linarith) hh.le
  rw [he]
  unfold lowerTest at ht
  unfold tiltLoss objective at h₃ h₄
  unfold objective at h₅ ⊢
  linarith only [h₃,h₄,h₅,h₆,ht]

end Chord

end TetrominoDeposition.Cell
