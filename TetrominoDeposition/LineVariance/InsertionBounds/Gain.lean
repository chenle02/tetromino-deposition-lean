/-
Le Chen. T:line-variance. Coupled insertion before an arbitrary fixed suffix, including the
sum over vertical anchors. Book, Chapter 12.
-/
module

public import TetrominoDeposition.LineVariance.InsertionBounds.Rise
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.LineVariance.B2

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} {g : Mark}

def delta (v : List (Letter L)) (a : Letter L) (h : Surface L) : ℝ :=
  run v (launch h a) 0 - run v h 0

lemma delta_nonneg (hL : 9 ≤ L) (v : List (Letter L)) (a : Letter L) (h : Surface L) :
    0 ≤ delta v a h := by
  apply sub_nonneg.mpr
  simpa only [add_zero] using run_compare (fits hL v) h (launch h a) 0
    (fun y => by rw [add_zero]; exact launch_grows (a := a) (width_lt hL a.2) h y) 0

lemma vertical_at (hL : 9 ≤ L) (hg : ¬ Cell.interacting g) (x : ZMod L) (h : Surface L) :
    launch h (x,g) x = h x + ((piece g.1).card : ℝ) := by
  obtain ⟨hf,hr,hw⟩ := vertical_row g hg
  have hi : (0 : ℤ) ∈ footprint g := by simp [hf]
  have e := on_foot (a := (x,g)) (width_lt hL g) hi h
  obtain ⟨c,hc,he⟩ := (Cell.real_row hi (fun b => h (x+b))).1
  have h0 : c = 0 := Finset.mem_singleton.mp (hr ▸ (show c ∈ readers g from hc))
  simpa only [h0, Int.cast_zero, add_zero, hw, Int.cast_natCast] using e.trans he.symm

lemma vertical_upper (hL : 9 ≤ L) (hg : ¬ Cell.interacting g)
    (v : List (Letter L)) (x : ZMod L) (h : Surface L) :
    delta v (x,g) h ≤ ((piece g.1).card : ℝ) := by
  rw [delta, sub_le_iff_le_add']
  apply run_compare (fits hL v)
  intro y
  by_cases hy : x = y
  · subst y
    exact (vertical_at hL hg x h).le
  · have hf : ∀ i ∈ footprint g, x + i ≠ y := by
      simp [(vertical_row g hg).1,hy]
    rw [off_foot _ _ _ hf]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma top (hL : 9 ≤ L) (v : List (Letter L)) (h : Surface L) :
    IsGreatest ((fun p : List ℤ × ℤ × ℤ => h p.2.1 + (p.2.2 : ℝ)) '' Paths v 0)
      (run v h 0) := by
  simpa only [Int.cast_zero] using paths_top (fits hL v) h 0

/-- An old maximizing path collects the entire vertical increment at its
input. All other anchors have nonnegative gain. -/
lemma vertical_sum [NeZero L] (hL : 9 ≤ L) (hg : ¬ Cell.interacting g)
    (v : List (Letter L)) (h : Surface L) :
    ((piece g.1).card : ℝ) ≤ ∑ x, delta v (x,g) h := by
  obtain ⟨p,hp,he⟩ := (top hL v h).1
  refine le_trans (b := delta v ((p.2.1 : ZMod L),g) h) ?_
    (Finset.single_le_sum (f := fun x => delta v (x,g) h)
      (fun _ _ => delta_nonneg hL v _ h) (Finset.mem_univ _))
  have hm := (top hL v (launch h ((p.2.1 : ZMod L),g))).2 (mem_image_of_mem _ hp)
  simp only [vertical_at hL hg] at hm
  simp only at he
  unfold delta
  linarith only [hm,he]

/-- Choose one written input using only the letter and suffix. For each
path that reads a written input, changing the incoming surface adds the
same change of landing level to its score. -/
lemma chosen (hL : 9 ≤ L) (hg : Cell.interacting g)
    (v : List (Letter L)) (x : ZMod L) :
    ∃ i ∈ footprint g, ∀ h : Surface L,
      delta v (x,g) h ≤ launch h (x,g) (x+i) - h (x+i) := by
  let S := {p | p ∈ Paths v 0 ∧ ∃ i ∈ footprint g, x + i = (p.2.1 : ZMod L)}
  have hw := width_lt hL g
  have pick : ∃ i ∈ footprint g, ∀ h : Surface L, ∀ q ∈ S,
      launch h (x,g) q.2.1 + (q.2.2 : ℝ) ≤ run v h 0 + (launch h (x,g) (x+i) - h (x+i)) := by
    by_cases hs : S.Nonempty
    · obtain ⟨p,⟨hp,i,hi,ei⟩,hm⟩ := S.exists_max_image
        (fun p => launch 0 (x,g) p.2.1 + (p.2.2 : ℝ)) ((paths_finite v 0).sep _) hs
      refine ⟨i,hi,fun h q hq => ?_⟩
      obtain ⟨b,hb,eb⟩ := hq.2
      have hmax := hm q hq
      have hold := (top hL v h).2 (mem_image_of_mem _ hp)
      simp only [← ei, ← eb, covered_level hg hw x _ hi, covered_level hg hw x _ hb]
        at hmax hold ⊢
      linarith only [hmax,hold]
    · exact ⟨0,(Cell.catalogue_moves g hg).1.1,fun _ q hq => (hs ⟨q,hq⟩).elim⟩
  obtain ⟨i,hi,hm⟩ := pick
  refine ⟨i,hi,fun h => ?_⟩
  obtain ⟨q,hq,he⟩ := (top hL v (launch h (x,g))).1
  rw [delta, sub_le_iff_le_add', ← he]
  by_cases hq' : ∃ b ∈ footprint g, x + b = (q.2.1 : ZMod L)
  · exact hm h q ⟨hq,hq'⟩
  · push Not at hq'
    simp only [off_foot (x,g) h _ hq']
    exact ((top hL v h).2 (mem_image_of_mem _ hq)).trans
      (le_add_of_nonneg_right (sub_nonneg.mpr (launch_grows (a := (x,g)) hw h _)))

variable [NeZero L] (μ : Measure Mark) (j : ℕ)

lemma gain_eq (v : List (Letter L)) (a : Letter L) :
    insertionGain L μ j v a = mean L μ j (delta v a) := by
  simp only [insertionGain, avg, run_append, mean, delta]
  rfl

lemma gainBounds : GainBounds := by
  rintro L _ hL μ _ j v ⟨x,g⟩
  dsimp only
  rw [gain_eq]
  refine ⟨integral_nonneg fun _ => delta_nonneg hL v _ _, ?_, ?_⟩
  · intro hg
    have hd : mean L μ j (delta v (x,g)) ≤ ((piece g.1).card : ℝ) :=
      (mean_le (μ := μ) (j := j) (vertical_upper hL hg v x)).trans_eq (mean_const _)
    exact ⟨hd.trans (area_le g),hd⟩
  · intro hg
    obtain ⟨i,hi,he⟩ := chosen hL hg v x
    have hd := (mean_le (μ := μ) (j := j) he).trans (rise_upper μ j hL hi x)
    exact ⟨hd.trans (uniform_upper μ j g L),hd⟩

open scoped Classical

lemma verticalContribution : VerticalContribution := by
  intro L _ hL μ _ j v
  rw [letter_sum]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro g
  by_cases hg : Cell.interacting g
  · simp [verticalGain,hg]
  · simp only [verticalGain,hg,ite_false,gain_eq]
    rw [← mean_sum]
    exact (mean_const _).symm.le.trans (mean_le fun h => vertical_sum hL hg v h)

end TetrominoDeposition.LineVariance.B2
