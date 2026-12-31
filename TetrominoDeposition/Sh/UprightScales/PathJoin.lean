/-
Le Chen. I4a, following SQ1 Q4f, deterministic extension of a flat score to a later
output. Book, Chapter 20. Adapted from Sh/Scales/PathJoin.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PathCut
public import TetrominoDeposition.Sh.Cut

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set

namespace TetrominoDeposition.Sh.UprightScales

open Graphical

variable {n : Counts} {s t p T τ : Time} {i x y j : ℤ}

/-- Any finite lower bound for the suffix passage can be added to
the flat maximum at the connecting site. -/
lemma flat_extend (hn : good n) (hst : s ≤ t) {d : ℝ}
    (hxy : (d : WithBot ℝ) ≤ best (3/4) n full s t x y) :
    run (3/4) n full 0 0 s x + d ≤ run (3/4) n full 0 0 t y := by
  have hnz : best (3/4) n full s t x y ≠ ⊥ :=
    ne_bot_of_gt ((WithBot.bot_lt_coe d).trans_le hxy)
  obtain ⟨b, hb, l, hl⟩ := optimal hn hst hnz
  rw [hb, WithBot.coe_le_coe] at hxy
  obtain ⟨u, a, e, he, ha⟩ :=
    (run_max (ρ := 3/4) (b := full) (s := 0) (t := s) (y := x) hn 0).1
  rw [Pi.zero_apply, zero_add] at ha
  have hw : moves (3/4) n full 0 y (Ioc 0 t) (l ++ e) u (a + b) :=
    (split_moves bot_le hst).2 ⟨x, l, e, a, b, hl, he, rfl, rfl⟩
  exact (add_le_add ha.le hxy).trans (flat_word_le hn hw)

/-- The connector of duration τ and the two planned words of durations
T − p and T. The input, two intermediate sites and output are arbitrary. -/
lemma flat_join_three (hn : good n) (hp : p ≤ T) {a b d : ℝ}
    (h₁ : (a : WithBot ℝ) ≤ best (3/4) n full p (p + τ) i x)
    (h₂ : (b : WithBot ℝ) ≤ best (3/4) n full (p + τ) (T + τ) x y)
    (h₃ : (d : WithBot ℝ) ≤ best (3/4) n full (T + τ) (2 * T + τ) y j) :
    run (3/4) n full 0 0 p i + a + b + d ≤ run (3/4) n full 0 0 (2 * T + τ) j := by
  have ht : T ≤ 2 * T := by rw [two_mul]; exact le_add_of_nonneg_right bot_le
  have hix := flat_extend hn (le_add_of_nonneg_right bot_le) h₁
  have hxy := flat_extend hn (add_le_add hp le_rfl) h₂
  have hyj := flat_extend hn (add_le_add ht le_rfl) h₃
  exact (add_le_add ((add_le_add hix le_rfl).trans hxy) le_rfl).trans hyj

/-- In centred units, subtract exactly the three allowed losses.
The terminal time is independent of the time p of the initial excess. -/
lemma flat_join_excess (hn : good n) (hp : p ≤ T) {v z A D E : ℝ}
    (hz : z < run (3/4) n full 0 0 p i - (p : ℝ) * v)
    (h₁ : (↑((τ : ℝ) * v - A) : WithBot ℝ) ≤ best (3/4) n full p (p + τ) i x)
    (h₂ : (↑(((T - p : Time) : ℝ) * v - D) : WithBot ℝ) ≤
      best (3/4) n full (p + τ) (T + τ) x y)
    (h₃ : (↑((T : ℝ) * v - E) : WithBot ℝ) ≤ best (3/4) n full (T + τ) (2 * T + τ) y j) :
    z - (A + D + E) < run (3/4) n full 0 0 (2 * T + τ) j - ((2 * T + τ : Time) : ℝ) * v := by
  have h := flat_join_three hn hp h₁ h₂ h₃
  rw [NNReal.coe_sub hp] at h
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
  linarith only [h, hz]

end TetrominoDeposition.Sh.UprightScales
