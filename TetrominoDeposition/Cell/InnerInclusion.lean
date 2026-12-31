/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.InnerSlopeTest
public import TetrominoDeposition.Cell.InnerDistance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {a s x y w p z h e d b r t X Y Z m θ L R : ℝ}

lemma transfer_allowance
    (hx : X ∈ allowed v a s w e) (hy : y ∈ Icc (-a) a)
    (hY : Y ∈ allowed v a s y h) (hb : (y-w)*(Y-X) ≤ 8*(e+h)) :
    Y ∈ allowed v a s w (9*(e+h)) := by
  intro z hz
  linarith [hx y hy,hY z hz]

lemma middle_comparison (hv : ConvexOn ℝ univ v) (ha : 0 < a)
    (hs : 0 < s) (hh : 0 < h) (hw : |w| < a) (he : 0 ≤ e)
    (hx : X ∈ allowed v a s w e) :
    let J := nearSlopes v a s X h
    let L := sInf J
    let R := sSup J
    let d := R-L
    ∀ y ∈ Icc (L+d/4) (R-d/4),
      edgeDist a w*h ≤ 5*edgeDist a y*(e+h) ∧
      allowed v a s y h ⊆ allowed v a s w (9*(e+h)) := by
  intro J L R d y hy
  have hd : 0 < d := level_length hv ha hs hh X
  have hi : J = Icc L R := near_interval hv ha hs hh X
  have hwm : w ∈ Icc (-a) a := abs_le.mp hw.le
  obtain ⟨h₁,h₂,h₃⟩ := middle_points hd hy
  rw [← hi] at h₁ h₂ h₃
  have ht : |w-y| * h ≤ d*(e+h) := by
    refine (level_distance hv ha hs hh hwm h₁).trans ?_
    rw [add_comm e]
    exact mul_le_mul_of_nonneg_left (add_le_add_right ((loss_iff hv ha).mp hx) _) hd.le
  obtain ⟨hl,hr⟩ := near_extrema hv ha hh s X
  refine ⟨distance_edge hh he hl.1.1.1 hr.1.1.2 hy ht,?_⟩
  intro Y hY
  exact transfer_allowance hx h₁.1 hY
    (price_error hh he ht (middle_test hv ha hd h₁.1 h₂ h₃ hY))

end Chord

end TetrominoDeposition.Cell
