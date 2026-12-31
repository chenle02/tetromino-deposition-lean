/-
Le Chen. Exchanging two crossing paths and charging the change of tilt. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RecordPairEvent
public import TetrominoDeposition.Cell.PassageValue
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

private lemma exchange_passage (h : Exchange.ExchangeStarts)
    {n : Counts} {b : Marks} {s t : Time} {x y i j p q : ℤ}
    (hn : good n) (hst : s ≤ t) (hxy : x < y) (hji : j ≤ i)
    (hp : passage n b s t i x = ↑p) (hq : passage n b s t j y = ↑q) :
    ∃ k m : ℤ, passage n b s t j x = ↑k ∧ passage n b s t i y = ↑m ∧ p+q ≤ k+m := by
  obtain ⟨cs,hcs⟩ := ((passage_coe hn hst).mp hp).1
  obtain ⟨ds,hds⟩ := ((passage_coe hn hst).mp hq).1
  obtain ⟨es,fs,a,d,he,hf,ha⟩ := h n b hn.1 s t hst x y hxy cs ds i j p q hcs hds hji
  have h₁ := best_weight (b := b) (x := j) (y := x) (q := a) hn hst ⟨es,he⟩
  have h₂ := best_weight (b := b) (x := i) (y := y) (q := d) hn hst ⟨fs,hf⟩
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h₁))
  obtain ⟨m,hm⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h₂))
  rw [← hk,WithBot.coe_le_coe] at h₁
  rw [← hm,WithBot.coe_le_coe] at h₂
  exact ⟨k,m,hk.symm,hm.symm,ha.symm.le.trans (add_le_add h₁ h₂)⟩

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {u w r p q C D : ℝ} {x y i j : ℤ}

/-- After exchanging, optimization at the new endpoints can only help. -/
lemma exchange_scores (h : LineInput.{v}) (hn : good (X.N ω)) (hxy : x < y)
    (hji : j ≤ i) (hp : X.HasScore 0 r u i x ω p) (hq : X.HasScore 0 r u j y ω q) :
    ∃ a b, X.HasScore 0 r u j x ω a ∧ X.HasScore 0 r u i y ω b ∧ p+q ≤ a+b := by
  obtain ⟨k,hk,rfl⟩ := hp
  obtain ⟨m,hm,rfl⟩ := hq
  obtain ⟨a,b,ha,hb,hab⟩ := exchange_passage h.2.1 hn (X.slab 0 r).property hxy hji hk hm
  refine ⟨_,_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,?_⟩
  have hle : (k : ℝ)+m ≤ (a : ℝ)+b := by exact_mod_cast hab
  linarith only [mul_le_mul_of_nonneg_left hle X.d_pos.le]

/-- When the tilted maximizer crosses the distant central winner, the
latter reaches zero with loss at most the price increment. -/
lemma exchange_price (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hc : (0 < y ∧ j ≤ i) ∨ (y < 0 ∧ i ≤ j))
    (hi : X.HasScore 0 r w i 0 ω (X.score 0 r w 0 ω))
    (hj : X.HasScore 0 r u j y ω (X.score 0 r u y ω))
    (hb : X.score 0 r w y ω - X.score 0 r u y ω + (w-u)*y -
      (X.score 0 r w 0 ω - X.score 0 r u 0 ω) ≤ C*D) :
    ∃ q, X.HasScore 0 r u j 0 ω q ∧ X.score 0 r u 0 ω - C*D ≤ q := by
  have hu := hi.tilt u
  simp only [Int.cast_zero,sub_zero] at hu
  obtain ⟨p,q,hp,hq,he⟩ : ∃ p q, X.HasScore 0 r u j 0 ω p ∧ X.HasScore 0 r u i y ω q ∧
      X.score 0 r w 0 ω + (u-w)*i + X.score 0 r u y ω ≤ p+q := by
    rcases hc with ⟨hy,hji⟩|⟨hy,hij⟩
    · exact exchange_scores h hn hy hji hu hj
    · obtain ⟨a,b,ha,hb',hle⟩ := exchange_scores h hn hy hij hj hu
      exact ⟨b,a,hb',ha,by linarith only [hle]⟩
  exact ⟨p,hp,by linarith only [he,(hq.tilt w).le_score hn hd,hb]⟩

end TetrominoDeposition.Ages.Diagram
