/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.ChordGeometryTarget
public import Mathlib.Analysis.Convex.Slope

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {A B a u w x y z ω c h s t e d p k X Y : ℝ}

lemma interior_all (x : ℝ) : x ∈ interior (univ : Set ℝ) := by simp

lemma left_below (hv : ConvexOn ℝ univ v) :
    leftRate v x ≤ p ↔ ∀ y < x, v x-v y ≤ p*(x-y) := by
  constructor
  · intro h y hy
    have he := (hv.slope_le_leftDeriv_of_mem_interior (mem_univ _) (interior_all x) hy).trans h
    rw [slope_def_field] at he
    exact (div_le_iff₀ (sub_pos.mpr hy)).mp he
  intro h
  rw [leftRate,hv.leftDeriv_eq_sSup_slope_of_mem_interior (interior_all x)]
  refine csSup_le ⟨_,x-1,⟨mem_univ _,by linarith⟩,rfl⟩ ?_
  rintro _ ⟨y,⟨_,hy⟩,rfl⟩
  rw [slope_comm,slope_def_field]
  exact (div_le_iff₀ (sub_pos.mpr hy)).mpr (h y hy)

lemma left_support (hv : ConvexOn ℝ univ v) (x y : ℝ) :
    (y-x)*leftRate v x ≤ v y-v x := by
  rcases lt_trichotomy x y with h|h|h
  · have he := (hv.leftDeriv_le_rightDeriv_of_mem_interior (interior_all x)).trans
      (hv.rightDeriv_le_slope_of_mem_interior (interior_all x) (mem_univ _) h)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h),mul_comm] at he
    exact he
  · simp [h]
  · linarith [(left_below hv).mp (le_refl (leftRate v x)) y h]

end Chord

end TetrominoDeposition.Cell
