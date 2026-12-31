/-
Le Chen. Exchange of crossing routes as an inequality of passage values, and reach of the
sites between two reached outputs. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.ReachExchange
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell

variable {n : Counts} {b : Marks} {s t : Time} {x y i j : ℤ}

/-- L:exchange-starts as an inequality: a start on the left gains relatively
toward the left output. -/
lemma passage_monge (hn : good n) (hst : s ≤ t) (hyx : y ≤ x) (hij : i < j) :
    passage n b s t y j + passage n b s t x i ≤
      passage n b s t y i + passage n b s t x j := by
  by_cases h1 : passage n b s t y j = ⊥
  · rw [h1, WithBot.bot_add]; exact bot_le
  by_cases h2 : passage n b s t x i = ⊥
  · rw [h2, WithBot.add_bot]; exact bot_le
  obtain ⟨p, hp, cs, hcs⟩ := optimal_weight hn hst h1
  obtain ⟨q, hq, ds, hds⟩ := optimal_weight hn hst h2
  obtain ⟨_, _, wi, wj, ri, rj, he⟩ :=
    Exchange.exchangeStarts n b hn.1 s t hst i j hij ds cs x y q p hds hcs hyx
  have hi := best_weight (b := b) hn hst (show wi ∈ weightsAt n b s t y i from ⟨_, ri⟩)
  have hj := best_weight (b := b) hn hst (show wj ∈ weightsAt n b s t x j from ⟨_, rj⟩)
  rw [hp, hq]
  calc ((p : WithBot ℤ) + q) = ((wi + wj : ℤ) : WithBot ℤ) := by
        rw [← WithBot.coe_add]; congr 1; omega
    _ = (wi : WithBot ℤ) + wj := WithBot.coe_add _ _
    _ ≤ _ := add_le_add hi hj

/-- A start reaching an output reaches every site between itself and it,
on the right of the start. -/
lemma reach_right (hn : good n) (hst : s ≤ t) (h : passage n b s t x j ≠ ⊥)
    (hxi : x ≤ i) (hij : i < j) : passage n b s t x i ≠ ⊥ := by
  have hs : passage n b s t i i ≠ ⊥ :=
    ne_bot_of_gt ((WithBot.bot_lt_coe 0).trans_le (passage_stay hn hst))
  have hc := passage_monge (b := b) (s := s) (t := t) (y := x) (x := i) hn hst hxi hij
  intro hb
  rw [hb, WithBot.bot_add] at hc
  have hl : passage n b s t x j + passage n b s t i i ≠ ⊥ := by
    rw [ne_eq, WithBot.add_eq_bot, not_or]; exact ⟨h, hs⟩
  exact hl (le_bot_iff.mp hc)

/-- The mirror image: on the left of the start. -/
lemma reach_left (hn : good n) (hst : s ≤ t) (h : passage n b s t x j ≠ ⊥)
    (hji : j < i) (hix : i ≤ x) : passage n b s t x i ≠ ⊥ := by
  have hs : passage n b s t i i ≠ ⊥ :=
    ne_bot_of_gt ((WithBot.bot_lt_coe 0).trans_le (passage_stay hn hst))
  have hc := passage_monge (b := b) (s := s) (t := t) (y := i) (x := x) hn hst hix hji
  intro hb
  rw [hb, WithBot.add_bot] at hc
  have hl : passage n b s t i i + passage n b s t x j ≠ ⊥ := by
    rw [ne_eq, WithBot.add_eq_bot, not_or]; exact ⟨hs, h⟩
  exact hl (le_bot_iff.mp hc)

/-- A start reaching both 0 and m ≥ 0 reaches every site of [0,m]. -/
lemma reach_between (hn : good n) (hst : s ≤ t) {m : ℤ}
    (h0 : passage n b s t x 0 ≠ ⊥) (hm : passage n b s t x m ≠ ⊥)
    (hi0 : 0 ≤ i) (him : i ≤ m) : passage n b s t x i ≠ ⊥ := by
  rcases le_or_gt i x with hix | hxi
  · rcases hi0.eq_or_lt with rfl | hi0
    · exact h0
    · exact reach_left hn hst h0 hi0 hix
  · rcases him.eq_or_lt with rfl | him
    · exact hm
    · exact reach_right hn hst hm hxi.le him

end TetrominoDeposition.Cell.TwoProfiles
