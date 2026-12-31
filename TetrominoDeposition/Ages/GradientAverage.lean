/-
Le Chen. Transfer the averaged gradient estimate to every larger age. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GradientAverageLaw
public import TetrominoDeposition.Ages.GradientAverageSum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

/-- Contract the first side of the three-age triangle and sum the two
resulting estimates at offsets zero and t−T. No time continuity is used. -/
lemma gradient_average {u T a c C H N B : ℝ} (h : LineInput.{v})
    (hs : X.ScoreBounds a c C) (hg : X.GradientInput a H) (hu : |u| ≤ a)
    (hT : 0 < T) (hN : 0 ≤ N) (hd : ∀ z : ℝ, 0 ≤ z →
      N * X.ageDistance u (T+z) T ≤ 2*(X.mean (T+z) u - X.mean z u - X.mean T u) + B)
    (t : ℝ) (ht : T ≤ t) :
    N * X.ageDistance u t T ≤ 4*(T*X.speed u-X.mean T u) + 2*B := by
  have hp := sub_nonneg.mpr ht
  have hm (s : ℝ) (hs' : 0 ≤ s) : X.mean s u ≤ s*X.speed u :=
    ((hs.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 s hs').2.1
  refine gradient_average_sum (fun s => X.mean s u) hp hT.le hm ?_
  intro z hz
  have hc := (hg u hu).2 T hT.le (T+z) (le_add_of_nonneg_right hz) (t-T) hp
  rw [show T+z+(t-T) = t+z by ring, show T+(t-T) = t by ring] at hc
  refine (mul_le_mul_of_nonneg_left (X.gradient_triangle h hg hu hT.le ht hz) hN).trans ?_
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left hc hN).trans (hd z hz)) ?_
  rw [show t+z = T+(t-T+z) by ring]
  exact hd _ (add_nonneg hp hz)

end TetrominoDeposition.Ages.Diagram
