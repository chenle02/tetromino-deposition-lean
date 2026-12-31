/-
Le Chen. Moving left and repeating an anchor. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.ResetRow
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {g : Mark} {h k : Surface L} {Y Z : ℝ}

lemma rise_nonneg (hg : Cell.interacting g) : (0 : ℝ) ≤ weight g 0 1 := by
  exact_mod_cast (Cell.catalogue_moves g hg).1.2.2

lemma rise_eq (g : Mark) :
    (weight g 0 1 : ℝ) = (cap g 0 : ℝ) - (cost g 1 : ℝ) := by
  simp [weight,cap]

lemma anchor_level (g : Mark) (a : ZMod L) (h : Surface L) :
    launch h (a,g) a = level g a h + cap g 0 := by
  rw [level,sub_add_cancel]

lemma pass_left (hg : Cell.interacting g) (hw : Landing.width g < L)
    {a : ZMod L} (hh : Y + (cap g 0 : ℝ) ≤ h (a+1)) :
    Y + (weight g 0 1 : ℝ) ≤ level g a h := by
  have hm := (level_max hg hw a h).2 (mem_image_of_mem _ (Cell.catalogue_moves g hg).1.2.1)
  simp only [Int.cast_one] at hm
  rw [rise_eq]
  linarith

lemma anchor_nondec (hg : Cell.interacting g) (hw : Landing.width g < L)
    (a : ZMod L) (h : Surface L) : h (a+1) ≤ launch h (a,g) a := by
  have hp := pass_left hg hw (a := a) (h := h) (Y := h (a+1) - cap g 0)
    (sub_add_cancel _ _).le
  rw [anchor_level]
  linarith [rise_nonneg hg]

/-- For every offset, the second launch at the same anchor
raises its landing level by at least the diagonal weight there. -/
lemma repeat_gain (hg : Cell.interacting g) (hw : Landing.width g < L)
    (a : ZMod L) (h : Surface L) {c : ℤ} (hc : c ∈ footprint g) :
    level g a h + (weight g c c : ℝ) ≤ level g a (launch h (a,g)) := by
  have hm := (level_max hg hw a (launch h (a,g))).2
    (mem_image_of_mem _ (step_bounds g c hc).1)
  change launch h (a,g) (a+c) - (cost g c : ℝ) ≤ _ at hm
  rw [covered_level hg hw a h hc] at hm
  have he : (weight g c c : ℝ) = (cap g c : ℝ) - (cost g c : ℝ) := by
    simp [weight,cap]
  rwa [he,← add_sub_assoc]

lemma after_repeat (hg : Cell.interacting g) (hw : Landing.width g < L)
    {a : ZMod L} (hh : Y + (cap g 0 : ℝ) ≤ h (a+1))
    {j : ℤ} (hj : j ∈ footprint g) :
    Y + (cap g j : ℝ) ≤ level g a (launch h (a,g)) := by
  obtain ⟨c,hc,hle⟩ := reset_catalogue g hg j hj
  have hle' : (cap g j : ℝ) ≤ (weight g 0 1 : ℝ) + weight g c c := by exact_mod_cast hle
  linarith [pass_left hg hw hh,repeat_gain hg hw a h hc]

end TetrominoDeposition.Ring
