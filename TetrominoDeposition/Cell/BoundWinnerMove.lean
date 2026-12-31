/-
Le Chen. Extending the slope interval and controlling one more tracking step. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.InsideBuffer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Classical

variable {v : ℝ → ℝ} {a l V h X θ b g r e x y z p Z d m : ℝ}

def lowerTest (v : ℝ → ℝ) (θ l h y p Z : ℝ) :=
  θ*l*v y-θ*h ≤ p+y*Z

def upperTest (v : ℝ → ℝ) (θ l h y p Z : ℝ) :=
  p+y*Z ≤ θ*l*v y+θ*h

lemma winner_move (hf : ∀ x y, |v x-v y| ≤ |x-y|)
    (hl : 0 < l) (hh : 2*h ≤ l) (hθ : 0 < θ)
    (hm : lowerTest v θ l h y p Z)
    (h₁ : upperTest v θ l h (y-1) p Z) (h₂ : upperTest v θ l h (y+1) p Z) :
    |Z| ≤ 2*θ*l := by
  have hs (x : ℝ) (he : |x-y| = 1) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hf x y).trans_eq he)) (mul_pos hθ hl).le
  have hu := hs (y+1) (by simp)
  have hd := hs (y-1) (by rw [show y-1-y = -1 by ring,abs_neg,abs_one])
  have ht := mul_le_mul_of_nonneg_left hh hθ.le
  unfold lowerTest at hm
  unfold upperTest at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

lemma move_error (hl : 0 < l) (hθ : 0 < θ)
    (hX : |X| ≤ b*l) (hb : b ≤ 1) (hz : |Z| ≤ 2*θ*l) :
    |Z-θ*X| ≤ 3*θ*l := by
  have h := abs_sub Z (θ*X)
  rw [abs_mul,abs_of_pos hθ] at h
  linarith [mul_le_mul_of_nonneg_left
    (hX.trans (mul_le_of_le_one_left hl.le hb)) hθ.le]

lemma signed_move (hv : ConvexOn ℝ univ v) (hV : 0 < V) (hθ : 0 < θ)
    (hy : y ∈ Icc (-V) V) (hm : objective v l X m = bestValue v V l X)
    (ht : lowerTest v θ l h y p Z) (hu : upperTest v θ l h m p Z) :
    -2*θ*h ≤ (y-m)*(Z-θ*X) := by
  have h := mul_le_mul_of_nonneg_left (hm.trans_le (best_le hv hV l X hy)) hθ.le
  unfold objective at h
  unfold lowerTest at ht
  unfold upperTest at hu
  linarith

end Chord

end TetrominoDeposition.Cell
