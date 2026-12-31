/-
Le Chen. Launches and regularity of the reversed clock. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.AxisShift.BackLimits

@[expose] public section
noncomputable section

open Set Function
open scoped NNReal

namespace TetrominoDeposition.Shells.AxisShift

open Graphical

variable {n m : Counts}

/-- At t = a the old time is zero and its left limit equals its value. -/
lemma back_ring (hn : regular n) (hm : regular m) {a t : Time} {i : ℤ} (ht : 0 < t) :
    ring (back a n m) i t ↔ (t ≤ a ∧ ring n i (a-t)) ∨ (a < t ∧ ring m i (t-a)) := by
  rcases le_or_gt t a with h|h
  · simp only [h,h.not_gt,true_and,false_and,or_false]
    have hb := (hn i).2.1.le_leftLim (tsub_lt_self (ht.trans_le h) ht)
    unfold ring
    rw [and_iff_right ht,back_prefix_left hn hm ht h i,back_prefix hm h i,
      tsub_lt_tsub_iff_left_of_le hb]
    refine ⟨fun hj => ⟨?_,hj⟩,And.right⟩
    apply pos_of_ne_zero
    intro he
    rw [he,leftLim_eq_of_isBot (show IsBot (0 : Time) from fun _ => bot_le)] at hj
    exact (lt_irrefl _ hj)
  · simp only [h,h.not_ge,true_and,false_and,false_or]
    unfold ring
    rw [and_iff_right ht,and_iff_right (tsub_pos_of_lt h),back_beyond_left hn hm h i,
      back_beyond hn h.le i,add_lt_add_iff_left]

lemma back_finite (hn : regular n) (hm : regular m) (a T : Time) (i : ℤ) :
    {t | t ≤ T ∧ ring (back a n m) i t}.Finite := by
  have hx := ((hn i).2.2.2.1 a).image (fun s => a-s)
  have hy := ((hm i).2.2.2.1 T).image (fun s => s+a)
  apply (hx.union hy).subset
  rintro t ⟨hle,hr⟩
  rcases (back_ring hn hm hr.1).mp hr with ⟨h,hj⟩ | ⟨h,hj⟩
  · exact .inl ⟨a-t,⟨tsub_le_self,hj⟩,tsub_tsub_cancel_of_le h⟩
  · exact .inr ⟨t-a,⟨tsub_le_self.trans hle,hj⟩,tsub_add_cancel_of_le h.le⟩

lemma back_regular (hn : regular n) (hm : regular m) (a : Time) :
    regular (back a n m) := by
  intro i
  refine ⟨by simp [back,(hm i).1],back_mono hn hm a i,back_cadlag hn hm a i,
    fun T => back_finite hn hm a T i,?_⟩
  intro t hr
  rcases (back_ring hn hm hr.1).mp hr with ⟨h,hj⟩ | ⟨h,hj⟩
  · obtain ⟨he,hq⟩ := (hn i).2.2.2.2 _ hj
    constructor
    · rw [back_prefix hm h i,back_prefix_left hn hm hr.1 h i]
      have := (hn i).2.1.le_leftLim (tsub_lt_self (hr.1.trans_le h) hr.1)
      omega
    · intro j hj'
      rw [back_prefix hm h j,back_prefix_left hn hm hr.1 h j,hq j hj']
  · obtain ⟨he,hq⟩ := (hm i).2.2.2.2 _ hj
    constructor
    · rw [back_beyond hn h.le i,back_beyond_left hn hm h i,he,add_assoc]
    · intro j hj'
      rw [back_beyond hn h.le j,back_beyond_left hn hm h j,hq j hj']

end TetrominoDeposition.Shells.AxisShift
