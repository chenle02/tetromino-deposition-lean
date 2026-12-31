/-
Le Chen. Control outside the repeated footprint. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Rise
public import TetrominoDeposition.Ring.Sweep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {g : Mark} {h k : Surface L} {Y Z : ℝ}

lemma sweep_tail (g : Mark) (a : ZMod L) (n : ℕ) (h : Surface L) :
    run (sweep g a (n+1)) h = launch (run (sweep g (a+1) n) h) (a,g) := by
  rw [sweep,run_snoc]

/-- At any visited anchor some column of a deposited piece gives the
height there. All such levels are bounded by the last landing level. -/
lemma sweep_ceiling (hg : Cell.interacting g) (hw : Landing.width g < L)
    (a : ZMod L) (n : ℕ) (h : Surface L) (x : ZMod L)
    (hx : (x,g) ∈ sweep g a (n+1)) :
    ∃ j ∈ footprint g, run (sweep g a (n+1)) h x ≤
      level g a (run (sweep g (a+1) n) h) + cap g j := by
  induction n generalizing a with
  | zero =>
    have he : x = a := by simpa [sweep] using hx
    rw [sweep_tail,he,anchor_level]
    exact ⟨0,(Cell.catalogue_moves g hg).1.1,le_rfl⟩
  | succ n ih =>
    rw [sweep_tail]
    by_cases hit : ∃ j ∈ footprint g, a + j = x
    · obtain ⟨j,hj,rfl⟩ := hit
      exact ⟨j,hj,(covered_level hg hw _ _ hj).le⟩
    push Not at hit
    rw [off_foot (a,g) _ x hit]
    have hne : x ≠ a := by
      intro he
      exact hit 0 (Cell.catalogue_moves g hg).1.1 (by simp [he])
    rw [sweep,List.mem_append,List.mem_singleton] at hx
    obtain ⟨j,hj,hb⟩ := ih (a+1) (hx.resolve_right (fun he => hne (Prod.mk.inj he).1))
    refine ⟨j,hj,hb.trans (add_le_add ?_ le_rfl)⟩
    refine (le_add_of_nonneg_right (rise_nonneg hg)).trans (pass_left hg hw ?_)
    rw [sweep_tail,anchor_level]

lemma outside_repeat (hg : Cell.interacting g) (hw : Landing.width g < L)
    (a : ZMod L) (n : ℕ) (h : Surface L) (x : ZMod L)
    (hx : (x,g) ∈ sweep g a (n+1)) (ho : ∀ j ∈ footprint g, a + j ≠ x) :
    launch (run (sweep g a (n+1)) h) (a,g) x ≤ level g a (run (sweep g a (n+1)) h) := by
  have hne : x ≠ a := by
    intro he
    exact ho 0 (Cell.catalogue_moves g hg).1.1 (by simp [he])
  rw [sweep,List.mem_append,List.mem_singleton] at hx
  have hm := hx.resolve_right (fun he => hne (Prod.mk.inj he).1)
  cases n with
  | zero => simp [sweep] at hm
  | succ n =>
    obtain ⟨j,hj,hb⟩ := sweep_ceiling hg hw (a+1) n h x hm
    rw [off_foot (a,g) _ x ho,sweep_tail,off_foot (a,g) _ x ho]
    refine hb.trans (after_repeat hg hw ?_ hj)
    rw [sweep_tail,anchor_level]

end TetrominoDeposition.Ring
