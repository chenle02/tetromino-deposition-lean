/-
Le Chen. Extending the slope interval and controlling one more tracking step. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.SafeTests

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Classical

variable {v : ℝ → ℝ} {a l V h X θ b g r e x y z p Z d m : ℝ}

lemma long_velocity (hθ : θ ≤ 1/13) (hX : |X| ≤ b*l)
    (hr : 0 < r) (hd : r ≤ d) (hz : d*|Z-θ*X| ≤ 12*θ*h) :
    |X-Z| ≤ b*((1-θ)*l)+12*θ*h/r := by
  have h₁ : |Z-θ*X| ≤ 12*θ*h/r :=
    (le_div_iff₀ hr).mpr (by linarith [mul_le_mul_of_nonneg_right hd (abs_nonneg (Z-θ*X))])
  have h₂ := abs_sub ((1-θ)*X) (Z-θ*X)
  rw [show (1-θ)*X-(Z-θ*X) = X-Z by ring,abs_mul,abs_of_pos (by linarith : 0 < 1-θ)] at h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hX (show 0 ≤ 1-θ by linarith)]

lemma long_tests (hv : ConvexOn ℝ univ v) (ha : 0 < V) (hl : 0 < l)
    (hX : |X| ≤ b*l) (hh : 0 < h) (hθ : 0 < θ) (hu : θ ≤ 1/13)
    (hr : 0 < r) (hd : r ≤ sSup (nearSlopes v V l X h)-sInf (nearSlopes v V l X h)) :
    safeTests v V b l X h θ r := by
  let J := nearSlopes v V l X h
  let d := sSup J-sInf J
  let y := (sInf J+sSup J)/2
  have hp : 0 < d := hr.trans_le hd
  have hj := near_interval hv ha hl hh X
  have hi : y ∈ Icc (sInf J+d/4) (sSup J-d/4) := by
    unfold y d
    unfold d at hp
    constructor <;> linarith
  obtain ⟨hy,h₁,h₂⟩ := middle_points hp hi
  change J = _ at hj
  rw [← hj] at hy h₁ h₂
  refine ⟨y,hy.1,{y-d/4,y+d/4},?_,?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · intro u h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · linarith [(abs_le.mpr h₁.1 : |y-d/4| ≤ V)]
    · linarith [(abs_le.mpr h₂.1 : |y+d/4| ≤ V)]
  intro p Z ht hb
  have hz := piece_width hv ha hθ hp hy.1 h₁ h₂ ht (hb _ (by simp)) (hb _ (by simp))
  have hm := track_minimum hv ha hl hh hθ hu hy ht hz
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hu hh.le],long_velocity hu hX hr hd hz⟩

end Chord

end TetrominoDeposition.Cell
