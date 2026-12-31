/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.PieceTests
public import TetrominoDeposition.Cell.TiltDistance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {a s x y w p z h e d b r t X Y Z m θ L R : ℝ}

lemma track_lower (hv : ConvexOn ℝ univ v) (ha : 0 < a)
    (hs : 0 < s) (hh : 0 < h) (hθ : 0 < θ) (hθ' : θ ≤ 1/13)
    (hy : y ∈ nearSlopes v a s X h)
    (hm : θ*s*v y-θ*h ≤ p+y*Z)
    (hz : (sSup (nearSlopes v a s X h)-sInf (nearSlopes v a s X h))*|Z-θ*X| ≤ 12*θ*h)
    (hx : x ∈ Icc (-a) a) :
    bestValue v a s X - 13*θ*h ≤ objective v ((1-θ)*s) (X-Z) x + p := by
  have hb := loss_nonneg hv ha s X hx
  have hc := piece_cost hh hb (level_distance hv ha hs hh hx hy) hz
  have ht := mul_nonneg (show 0 ≤ 1-13*θ by linarith) hb
  have hl := mul_le_mul_of_nonneg_left (best_le hv ha s X hy.1) hθ.le
  unfold tiltLoss objective at hc ht
  unfold objective at hl ⊢
  linarith

lemma track_minimum (hv : ConvexOn ℝ univ v) (ha : 0 < a)
    (hs : 0 < s) (hh : 0 < h) (hθ : 0 < θ) (hθ' : θ ≤ 1/13)
    (hy : y ∈ nearSlopes v a s X h)
    (hm : θ*s*v y-θ*h ≤ p+y*Z)
    (hz : (sSup (nearSlopes v a s X h)-sInf (nearSlopes v a s X h))*|Z-θ*X| ≤ 12*θ*h) :
    bestValue v a s X - 13*θ*h ≤ bestValue v a ((1-θ)*s) (X-Z) + p := by
  obtain ⟨x,hx,he,_⟩ := best_point hv ha ((1-θ)*s) (X-Z)
  rw [he]
  exact track_lower hv ha hs hh hθ hθ' hy hm hz hx

lemma track_excess (hb : p+w*Z ≤ θ*s*v w+θ*h)
    (ht : bestValue v a s X - 13*θ*h ≤ bestValue v a ((1-θ)*s) (X-Z) + p) :
    tiltLoss v a ((1-θ)*s) (X-Z) w ≤ tiltLoss v a s X w + 14*θ*h := by
  unfold tiltLoss objective
  linarith

end Chord

end TetrominoDeposition.Cell
