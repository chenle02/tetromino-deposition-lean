/-
Le Chen. T:sh-order, I12e. The two pieces on unmodified clocks at any ordinary clock cut.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofInsertAxis

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Graphical (Counts good Time)
open Anchor (axis pre)
open Bar (pval edgeMarks sMax)
open Exchange.Windows (zero_past)

universe u

variable {s : System} {n : Counts} {r : Time} {J : Bool} {i x : ℤ} {p : History} {c : ℝ}

def incoming (s : System) (J : Bool) (n : Counts) (r : Time) (i : ℤ) : WithBot ℝ :=
  choose s J fun y => quarter (pval n edgeMarks r s.hor.toNNReal i y)

def outgoing (n : Counts) (r : Time) (i : ℤ) : WithBot ℝ :=
  quarter (sMax n edgeMarks r i)

lemma in_le (paths : UprightPaths.{u}) (hn : good n) (hr : r ≤ s.hor.toNNReal)
    (ho : Starts s J p c) (hp : p.Across (axis n) none (pre s.hor.toNNReal) (pre r))
    (he : p.finish = i) : ((c+pay p:ℝ):WithBot ℝ) ≤ incoming s J n r i := by
  have hh := pay_le paths hn hr hp rfl he
  rw [WithBot.coe_add]
  refine le_trans ?_ (choose_le ho)
  rw [sub_add_cancel]
  exact add_le_add le_rfl hh

lemma in_attain (paths : UprightPaths.{u}) (hn : good n) (hr : r ≤ s.hor.toNNReal)
    (hb : incoming s J n r i ≠ ⊥) :
    ∃ p c, Starts s J p c ∧ p.Across (axis n) none (pre s.hor.toNNReal) (pre r) ∧
      p.finish = i ∧ incoming s J n r i = ((c+pay p:ℝ):WithBot ℝ) := by
  obtain ⟨k,c,v,ho,hk,hv⟩ := choose_attained hb
  obtain ⟨p,hp,hy,hx,he⟩ := attained paths hn hr hk
  refine ⟨p,c,?_,hp,hx,?_⟩
  · rw [Starts,hy,add_sub_cancel_right]; exact ho
  · rw [he]; exact hv

lemma out_le (paths : UprightPaths.{u}) (hn : good n)
    (hp : Endpoints (axis n) none (pre r) (before 0) i x p) :
    (pay p:WithBot ℝ) ≤ outgoing n r i := by
  rw [zero_past] at hp
  exact (pay_le paths hn bot_le hp.1 hp.2.1 hp.2.2).trans
    (quarter_mono ((Bar.Winner.free hn edgeMarks r i).2 (mem_range_self x)))

lemma out_attain (paths : UprightPaths.{u}) (hn : good n) (r : Time) (i : ℤ) :
    ∃ p x, Endpoints (axis n) none (pre r) (before 0) i x p ∧
      outgoing n r i = (pay p:WithBot ℝ) := by
  obtain ⟨x,hx⟩ := (Bar.Winner.free hn edgeMarks r i).1
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (flat_ne hn r i)
  rw [← hx] at hv
  obtain ⟨p,hp,hy,hz,he⟩ := attained paths hn bot_le hv.symm
  rw [zero_past]
  exact ⟨p,x,⟨hp,hy,hz⟩,by rw [outgoing,← hx,he,hv]⟩

lemma in_cut (s : System) (J : Bool) (i : ℤ) :
    incoming s J s.counts s.rest.toNNReal i = arr s J (i - s.cut.2) := by
  rw [arr,sub_add_cancel]; rfl

lemma out_cut (hs : Admissible s) (i : ℤ) :
    outgoing s.counts s.rest.toNNReal i = (cont s (i - s.cut.2):WithBot ℝ) := by
  have hh := cont_eq hs (i - s.cut.2)
  rw [sub_add_cancel] at hh
  exact hh

end TetrominoDeposition.Sh.Upright.Windows
