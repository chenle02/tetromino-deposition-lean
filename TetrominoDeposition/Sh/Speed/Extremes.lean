/-
Le Chen. P:sh-chord, Chapter 20. Use the end of the reached interval in the direction of the
tilt increment. Work at output zero in physical time.
-/
module

public import TetrominoDeposition.Sh.Speed.Target
public import TetrominoDeposition.Cell.SpeedConvex

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Speed

open Graphical Cell
universe w

def outward (a : ℝ) := if 0 ≤ a then chordRight else chordLeft

variable {n : Counts} {b : Marks} {t : Time}

lemma projected (hr : ChordReachLaw.{w}) (hn : good n) (b : Marks) (t : Time) (a : ℝ) :
    IsGreatest ((fun i : ℤ => a * (i : ℝ)) '' chordReach n b t 0)
      (|a| * outward a n b t 0) := by
  rw [(hr.1 n hn b 0).1 t, zero_sub, zero_add]
  have hl : -(chordLeft n b t 0 : ℤ) ≤ (chordRight n b t 0 : ℤ) := by omega
  unfold outward
  split
  · next ha =>
    rw [abs_of_nonneg ha]
    refine ⟨⟨_, right_mem_Icc.mpr hl, by simp⟩, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi.2) ha
  · next ha =>
    have h := le_of_not_ge ha
    rw [abs_of_nonpos h, neg_mul, ← mul_neg]
    refine ⟨⟨_, left_mem_Icc.mpr hl, by simp⟩, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hi.1) h

lemma at_origin (i q : ℤ) :
    (i,q) ∈ choices n b 0 (initialWindow t) .output ↔ passage n b 0 t i 0 = ↑q := by
  simp [choices, initialWindow, EndFixed.start, EndFixed.finish]

lemma tilt_change (hr : ChordReachLaw.{w}) (hn : good n) (hd : exactDepth n)
    (b : Marks) (t : Time) (u v : ℝ) :
    lineScore n b 0 (initialWindow t) .output u ≤
      lineScore n b 0 (initialWindow t) .output v + |u-v| * outward (u-v) n b t 0 := by
  obtain ⟨⟨i,q⟩,hp,he⟩ := (score_is_max (b := b) (z := 0) (w := initialWindow t)
    (side := .output) (u := u) hn hd).1
  have hi : i ∈ chordReach n b t 0 := by
    change passage n b 0 t i 0 ≠ ⊥
    rw [(at_origin i q).mp hp]
    exact WithBot.coe_ne_bot
  have ha := (projected hr hn b t (u-v)).2 (mem_image_of_mem _ hi)
  have hv := (score_is_max (u := v) hn hd).2 (mem_image_of_mem _ hp)
  rw [← he]
  simp only [pay, EndFixed.start, EndFixed.finish, Int.cast_zero, zero_add, sub_zero] at hv ⊢
  linarith only [ha, hv]

lemma extreme_reward (hr : ChordReachLaw.{w}) (hn : good n) (hd : exactDepth n)
    (b : Marks) (t : Time) (u : ℝ) :
    |u| * outward u n b t 0 ≤ lineScore n b 0 (initialWindow t) .output u +
      4 * (scoreDepth n 0 (initialWindow t) .output : ℝ) := by
  obtain ⟨i,hi,he⟩ := (projected hr hn b t u).1
  obtain ⟨q,hq⟩ := WithBot.ne_bot_iff_exists.mp
    (show passage n b 0 t i 0 ≠ ⊥ from hi)
  have hp := (at_origin i q).mpr hq.symm
  have hv := (score_is_max (u := u) hn hd).2 (mem_image_of_mem _ hp)
  have hb : -(4 * (scoreDepth n 0 (initialWindow t) .output : ℝ)) ≤ (q : ℝ) := by
    exact_mod_cast (abs_le.mp (bound_choice hn hd hp).2).1
  rw [← he]
  simp only [pay, EndFixed.start, EndFixed.finish, Int.cast_zero, zero_add, sub_zero] at hv
  linarith only [hb,hv]

end TetrominoDeposition.Sh.Speed
