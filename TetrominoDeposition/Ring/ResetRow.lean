/-
Le Chen. Common landing level for a single launch in a reset sweep. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.ResetTarget
public import TetrominoDeposition.Ring.Dynamics
public import TetrominoDeposition.Cell.StepOpportunity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {g : Mark}

def cap (g : Mark) (j : ℤ) : ℤ := 1 + ((rows g j).sup id : ℕ)

def level (g : Mark) (a : ZMod L) (h : Surface L) : ℝ :=
  launch h (a,g) a - cap g 0

lemma cap_pos (g : Mark) (j : ℤ) : 0 < (cap g j : ℝ) := by
  have hp : 0 < cap g j := by unfold cap; omega
  exact_mod_cast hp

lemma weight_cap (g : Mark) (j c : ℤ) :
    (weight g j c : ℝ) = (cap g j : ℝ) - cost g c := by
  simp [weight, cap]

private lemma row_level_max (hw : Landing.width g < L) (a : ZMod L) (h : Surface L)
    {j : ℤ} (hj : j ∈ footprint g) :
    IsGreatest ((fun c : ℤ => h (a+c) - (cost g c : ℝ)) '' (readers g : Set ℤ))
      (launch h (a,g) (a+j) - cap g j) := by
  rw [on_foot (a := (a,g)) hw hj]
  obtain ⟨⟨c,hc,he⟩,hm⟩ := Cell.real_row hj (fun b => h (a+b))
  have e (b : ℤ) : h (a+b) - (cost g b : ℝ) + cap g j =
      h (a+b) + (weight g j b : ℝ) := by
    rw [weight_cap, sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-(cost g b : ℝ))]
  constructor
  · exact ⟨c,hc,eq_sub_iff_add_eq.mpr ((e c).trans he)⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact le_sub_iff_add_le.mpr ((e b).le.trans (hm (mem_image_of_mem _ hb)))

lemma level_max (hg : Cell.interacting g) (hw : Landing.width g < L)
    (a : ZMod L) (h : Surface L) :
    IsGreatest ((fun c : ℤ => h (a+c) - (cost g c : ℝ)) '' (readers g : Set ℤ))
      (level g a h) := by
  have hz : (0 : ℤ) ∈ footprint g := (Cell.catalogue_moves _ hg).1.1
  simpa only [level, Int.cast_zero, add_zero] using row_level_max hw a h hz

lemma covered_level (hg : Cell.interacting g) (hw : Landing.width g < L)
    (a : ZMod L) (h : Surface L) {j : ℤ} (hj : j ∈ footprint g) :
    launch h (a,g) (a+j) = level g a h + cap g j := by
  exact sub_eq_iff_eq_add.mp ((row_level_max hw a h hj).unique (level_max hg hw a h))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma reset_catalogue : ∀ g : Mark, Cell.interacting g → ∀ j ∈ footprint g,
    ∃ c ∈ footprint g, cap g j ≤ weight g 0 1 + weight g c c := by
  unfold Cell.interacting
  decide

end TetrominoDeposition.Ring
