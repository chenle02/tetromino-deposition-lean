/-
Le Chen. T:sh-order, I12e. Reading arrivals, free continuations and class maxima on the
relative axis. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofScores

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (Seg Offered)
open Bar (pval edgeMarks sMax)
open Graphical (Time)

universe u

variable {s : System} {a b : ℝ} {t u : Time} {J : Bool} {i j : ℤ} {c r : ℝ} {p : History}

lemma seg_le (paths : UprightPaths.{u}) (hs : Admissible s) (ha : -s.cut.1 ≤ a)
    (hb : b ≤ s.rest) (ht : a-s.rest = -(t:ℝ)) (hu : b-s.rest = -(u:ℝ))
    (hp : Seg s a b i j p) :
    (pay p : WithBot ℝ) ≤ quarter (pval s.counts edgeMarks u t (j+s.cut.2) (i+s.cut.2)) := by
  obtain ⟨q,⟨hq,hi,hj⟩,he⟩ := past_of_seg hs ha hb hp
  have hab := Exchange.Windows.before_iff.mp
    (show before a ≤ before b by rw [← hp.1.2.1,← hp.1.2.2]; exact hp.1.1.2.2.1)
  have hut : u ≤ t := NNReal.coe_le_coe.mp (by linarith)
  rw [ht,hu] at hq
  rw [← he]
  exact pay_le paths hs.good hut hq hi hj

lemma seg_attain (paths : UprightPaths.{u}) (hs : Admissible s) (ha : -s.cut.1 ≤ a)
    (hb : b ≤ s.rest) (hab : a ≤ b) (ht : a-s.rest = -(t:ℝ)) (hu : b-s.rest = -(u:ℝ))
    (h : quarter (pval s.counts edgeMarks u t (j+s.cut.2) (i+s.cut.2)) = (r:WithBot ℝ)) :
    ∃ p, Seg s a b i j p ∧ pay p = r := by
  have hut : u ≤ t := NNReal.coe_le_coe.mp (by linarith)
  obtain ⟨q,hq,hi,hj,he⟩ := attained paths hs.good hut h
  unfold path Anchor.path Anchor.pre at hq
  rw [← ht,← hu] at hq
  have hk := seg_of_past hs ha hb ⟨hq,hi,hj⟩
  rw [add_sub_cancel_right,add_sub_cancel_right] at hk
  exact ⟨_,hk,place_pay.trans he⟩

lemma le_arrival (paths : UprightPaths.{u}) (hs : Admissible s)
    (ho : Offered s J i c) (hp : Seg s (-s.cut.1) 0 i j p) :
    ((c+pay p:ℝ):WithBot ℝ) ≤ arr s J j := by
  obtain ⟨h,_,ht,hu⟩ := clock_times hs
  have hk : offer s J i c := by cases J <;> exact ho
  rw [WithBot.coe_add]
  exact le_trans (add_le_add le_rfl (seg_le paths hs le_rfl h.le ht hu hp)) (choose_le (v := fun y =>
    quarter (pval s.counts edgeMarks s.rest.toNNReal s.hor.toNNReal (j+s.cut.2) y)) hk)

lemma arrival_attained (paths : UprightPaths.{u}) (hs : Admissible s) (hb : arr s J j ≠ ⊥) :
    ∃ i c p, Offered s J i c ∧ Seg s (-s.cut.1) 0 i j p ∧
      arr s J j = ((c+pay p:ℝ):WithBot ℝ) := by
  obtain ⟨h,_,ht,hu⟩ := clock_times hs
  obtain ⟨i,c,r,ho,he,hv⟩ := choose_attained hb
  obtain ⟨p,hp,hr⟩ := seg_attain paths hs le_rfl h.le (neg_nonpos.mpr hs.time.1.le) ht hu he
  exact ⟨i,c,p,by cases J <;> exact ho,hp,by rw [hr]; exact hv⟩

lemma le_exit (paths : UprightPaths.{u}) (hs : Admissible s) (hp : Seg s 0 s.rest i j p) :
    (pay p : WithBot ℝ) ≤ (cont s i:WithBot ℝ) := by
  have he : s.rest-s.rest = -((0:Time):ℝ) := by simp
  have hv := seg_le paths hs (neg_nonpos.mpr hs.time.1.le) le_rfl (clock_times hs).2.2.2 he hp
  rw [← cont_eq hs i]
  exact hv.trans (quarter_mono ((Bar.Winner.free hs.good edgeMarks s.rest.toNNReal
    (i+s.cut.2)).2 (mem_range_self (j+s.cut.2))))

lemma exit_attained (paths : UprightPaths.{u}) (hs : Admissible s) (i : ℤ) :
    ∃ j p, Seg s 0 s.rest i j p ∧ cont s i = pay p := by
  obtain ⟨x,hx⟩ := (Bar.Winner.free hs.good edgeMarks s.rest.toNNReal (i+s.cut.2)).1
  have he : s.rest-s.rest = -((0:Time):ℝ) := by simp
  have hv := cont_eq hs i
  change quarter (sMax _ _ _ _) = _ at hv
  rw [← hx] at hv
  obtain ⟨p,hp,h⟩ := seg_attain (i := i) (j := x-s.cut.2) (r := cont s i) paths hs
    (neg_nonpos.mpr hs.time.1.le) le_rfl (clock_times hs).1.le (clock_times hs).2.2.2 he
    (by rw [sub_add_cancel]; exact hv)
  exact ⟨_,p,hp,h.symm⟩

end TetrominoDeposition.Sh.Upright.Windows
