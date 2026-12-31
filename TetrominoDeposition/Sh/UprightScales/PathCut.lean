/-
Le Chen. I4a, following SQ1 Q4f, deterministic helpers for Chapter 20. A physical cut for
every prefix of a backward word. Adapted from Sh/Scales/PathCut.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScalesTarget
public import TetrominoDeposition.Sh.Scores
public import TetrominoDeposition.Cell.SquareBlocksExit

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set

namespace TetrominoDeposition.Sh.UprightScales

open Graphical

variable {n : Counts} {T : Time} {x y : ℤ} {cs : List ℤ} {q : ℝ}

/-- The slope-zero score is the unpinned flat evolution. -/
lemma flat_score_eq_run (hn : good n) (t : Time) (i : ℤ) :
    score (3/4) n full i (Cell.initialWindow t) .output 0 = run (3/4) n full 0 0 t i := by
  simpa only [Cell.initialWindow, zero_mul, sub_zero, Pi.zero_def] using
    (incoming (ρ := 3/4) hn full i (Cell.initialWindow t) 0).symm

/-- An arbitrary flat word is bounded by the flat maximum at its output. -/
lemma flat_word_le (hn : good n) (hw : moves (3/4) n full 0 y (Ioc 0 T) cs x q) :
    q ≤ run (3/4) n full 0 0 T y :=
  (run_max (ρ := 3/4) (b := full) (s := 0) (t := T) (y := y) hn 0).2
    ⟨x, q, cs, hw, (zero_add q).symm⟩

/-- At any prefix, the word through the visited site is bounded by the
flat score there plus a finite passage to zero. The cut is chosen between
launches, so a prefix ending in a move also tests its new site. -/
lemma flat_prefix_cut (hn : good n) (hw : moves (3/4) n full 0 0 (Ioc 0 T) cs x q) (k : ℕ) :
    ∃ (p : Time) (d : ℝ), p ≤ T ∧ best (3/4) n full p T (cs.take k).sum 0 = ↑d ∧
      q ≤ run (3/4) n full 0 0 p (cs.take k).sum + d := by
  obtain ⟨⟨_, hr⟩, rfl⟩ := hw
  obtain ⟨p, j, j', hp, _, hl, he, _⟩ :=
    Cell.SquareBlocksProof.route_prefix hn.1 hr T (.inl rfl)
      (cs.take k) (cs.drop k) (List.take_append_drop k cs).symm
  have hwin : Ioc 0 T ∩ Ioi p = Ioc p T := by
    ext u
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨bot_le.trans_lt h.1, h.2⟩, h.1⟩⟩
  rw [hwin, zero_add] at hl
  rw [zero_add] at he
  have hmem : reward (3/4) (cs.take k) ∈ valuesAt (3/4) n full p T (cs.take k).sum 0 :=
    ⟨cs.take k, ⟨j, hl⟩, rfl⟩
  obtain ⟨d, hd, _⟩ := optimal hn hp (best_bot.not.mpr (Set.nonempty_of_mem hmem).ne_empty)
  refine ⟨p, d, hp, hd, ?_⟩
  have hearly := flat_word_le hn (cs := cs.drop k) (q := reward (3/4) (cs.drop k))
    (x := x) (y := (cs.take k).sum) (T := p) ⟨⟨j', he⟩, rfl⟩
  calc
    reward (3/4) cs = reward (3/4) (cs.drop k) + reward (3/4) (cs.take k) := by
      rw [add_comm, ← reward_append, List.take_append_drop]
    _ ≤ _ := add_le_add hearly (((best_coe hn hp).mp hd).2 hmem)

/-- Deterministic last comparison in Q4f. The forward allowance spends
one eighth of the slope and the suffix recovers one half. -/
lemma no_flatEscape_of_bounds (hn : good n) {v B h z : ℝ} (hh : 0 < h)
    (hf : ∀ p : Time, p ≤ T → ∀ i : ℤ, run (3/4) n full 0 0 p i ≤
      (p : ℝ) * v + z * B + h * |(i : ℝ)| / 8)
    (hs : ¬ Upright.Scale.Excess n T {0} v B h z)
    (hl : (T : ℝ) * v - z * B ≤ run (3/4) n full 0 0 T 0) :
    ¬ Upright.Scale.Escape n T (8 * z * (B / h)) := by
  rintro ⟨cs, x, hw, k, _, hfar⟩
  rw [flat_score_eq_run hn] at hw
  obtain ⟨p, d, hp, hd, hsum⟩ := flat_prefix_cut hn hw k
  let i : ℤ := (cs.take k).sum
  have hlate : d - ((T : ℝ) - p) * v + h / 2 * |(i : ℝ)| ≤ z * B := by
    apply le_of_not_gt
    intro hbad
    apply hs
    refine ⟨T - p, tsub_le_self, 0, rfl, i, d, ?_, ?_⟩
    · rwa [tsub_tsub_cancel_of_le hp]
    · simpa only [NNReal.coe_sub hp, Int.cast_zero, sub_zero] using hbad
  have hdist : |(i : ℝ)| ≤ 8 * z * (B / h) := by
    rw [← mul_div_assoc, le_div_iff₀ hh]
    linarith only [hl, hsum, hf p hp i, hlate]
  exact hfar.not_ge hdist

end TetrominoDeposition.Sh.UprightScales
