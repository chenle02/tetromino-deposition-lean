/-
Le Chen. Determined sites after repeating zero. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.FirstSweep
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {g : Mark} {h k : Surface L} {Y Z : ℝ}

/-- Above the reference levels the two translated profiles agree.
Below the levels, both candidates lose or tie at a determined row. -/
def linked (Y Z : ℝ) (h k : Surface L) : Prop :=
  ∀ x, h x - Y = k x - Z ∨ h x ≤ Y ∧ k x ≤ Z

lemma linked.symm (he : linked Y Z h k) : linked Z Y k h := by
  intro x
  exact (he x).imp Eq.symm And.symm

lemma linked_of_repeat [NeZero L] (hg : Cell.interacting g) (hw : Landing.width g < L)
    (h k : Surface L) :
    let p := run (sweep g 0 L) h
    let q := run (sweep g 0 L) k
    linked (level g 0 p) (level g 0 q) (launch p (0,g)) (launch q (0,g)) := by
  intro p q x
  by_cases hit : ∃ j ∈ footprint g, (0 : ZMod L) + j = x
  · obtain ⟨j,hj,rfl⟩ := hit
    left
    rw [covered_level hg hw 0 p hj,covered_level hg hw 0 q hj]
    ring
  push Not at hit
  have hx := sweep_all g x
  have he : L - 1 + 1 = L := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne L))
  right
  constructor
  · simpa only [he,p] using outside_repeat hg hw 0 (L-1) h x (by rwa [he]) hit
  · simpa only [he,q] using outside_repeat hg hw 0 (L-1) k x (by rwa [he]) hit

lemma level_le_of_link (hg : Cell.interacting g) (hw : Landing.width g < L)
    (a : ZMod L) (he : linked Y Z h k) (hk : Z ≤ level g a k) :
    level g a h - Y ≤ level g a k - Z := by
  obtain ⟨c,hc,hc'⟩ := (level_max hg hw a h).1
  change h (a+c) - (cost g c : ℝ) = level g a h at hc'
  rcases he (a+c) with hc₁ | hc₂
  · have hl := (level_max hg hw a k).2 (mem_image_of_mem _ hc)
    change k (a+c) - (cost g c : ℝ) ≤ level g a k at hl
    linarith
  · linarith [hc₂.1,Nat.cast_nonneg (α := ℝ) (cost g c)]

lemma linked_step (hg : Cell.interacting g) (hw : Landing.width g < L)
    (a : ZMod L) (he : linked Y Z h k) (hh : Y ≤ level g a h) (hk : Z ≤ level g a k) :
    linked Y Z (launch h (a,g)) (launch k (a,g)) := by
  have hd := le_antisymm (level_le_of_link hg hw a he hk)
    (level_le_of_link hg hw a he.symm hh)
  intro x
  by_cases hit : ∃ j ∈ footprint g, a + j = x
  · obtain ⟨j,hj,rfl⟩ := hit
    left
    rw [covered_level hg hw a h hj,covered_level hg hw a k hj]
    linarith
  push Not at hit
  rw [off_foot (a,g) h x hit,off_foot (a,g) k x hit]
  exact he x

end TetrominoDeposition.Ring
