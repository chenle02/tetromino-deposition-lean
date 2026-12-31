/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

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

lemma distance_edge (hh : 0 < h) (he : 0 ≤ e)
    (hl : -a ≤ L) (hr : R ≤ a)
    (hy : y ∈ Icc (L+(R-L)/4) (R-(R-L)/4))
    (hd : |w-y| * h ≤ (R-L)*(e+h)) :
    edgeDist a w*h ≤ 5*edgeDist a y*(e+h) := by
  have hp : 0 < e+h := by positivity
  obtain ⟨hy₁,hy₂⟩ := hy
  have hs : R-L ≤ 4*(a-|y|) := by
    rw [abs_eq_max_neg]
    rcases le_total y (-y) with h'|h'
    · rw [max_eq_right h']
      linarith
    rw [max_eq_left h']
    linarith
  have he' : edgeDist a w ≤ 1 := min_le_left _ _
  unfold edgeDist
  rcases le_total 1 (a-|y|) with h₁|h₁
  · rw [min_eq_left h₁]
    unfold edgeDist at he'
    linarith [mul_le_mul_of_nonneg_right he' hh.le]
  rw [min_eq_right h₁]
  have h₁' : min 1 (a-|w|) ≤ a-|y| + |w-y| := by
    refine (min_le_right _ _).trans ?_
    linarith [abs_sub_abs_le_abs_sub y w,abs_sub_comm y w]
  have hb : 0 ≤ a-|y| := by linarith
  linarith [mul_le_mul_of_nonneg_right h₁' hh.le,mul_le_mul_of_nonneg_right hs hp.le,
    mul_nonneg hb he]

lemma middle_points (hLR : 0 < R-L) (hy : y ∈ Icc (L+(R-L)/4) (R-(R-L)/4)) :
    y ∈ Icc L R ∧ y-(R-L)/4 ∈ Icc L R ∧ y+(R-L)/4 ∈ Icc L R := by
  obtain ⟨hl,hr⟩ := hy
  simp only [mem_Icc]
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

end Chord

end TetrominoDeposition.Cell
