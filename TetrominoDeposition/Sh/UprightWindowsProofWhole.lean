/-
Le Chen. T:sh-order, I12e. The total score over the ordinary horizon and the winning
inserted histories. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofInsertBuild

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

variable {s : System} {n : Counts} {J : Bool} {g : History} {c : ℝ}

def total (s : System) (J : Bool) (n : Counts) : WithBot ℝ :=
  choose s J (outgoing n s.hor.toNNReal)

lemma total_ne (hn : good n) (s : System) (J : Bool) : total s J n ≠ ⊥ := by
  obtain ⟨i,c,_,he⟩ := choose_eq s J (outgoing n s.hor.toNNReal)
  rw [total,he]
  exact WithBot.add_ne_bot.mpr ⟨WithBot.coe_ne_bot,flat_ne hn _ _⟩

lemma total_le (paths : UprightPaths.{u}) (hn : good n) (hg : Whole n s.hor.toNNReal g)
    (ho : Starts s J g c) : ((c+pay g:ℝ):WithBot ℝ) ≤ total s J n := by
  have hh := out_le paths hn (p := g) ⟨hg,rfl,rfl⟩
  rw [WithBot.coe_add]
  refine le_trans ?_ (choose_le ho)
  rw [sub_add_cancel]
  exact add_le_add le_rfl hh

lemma total_attain (paths : UprightPaths.{u}) (hn : good n) (s : System) (J : Bool) :
    ∃ g c, Whole n s.hor.toNNReal g ∧ Starts s J g c ∧
      ((c+pay g:ℝ):WithBot ℝ) = total s J n := by
  obtain ⟨k,c,v,ho,hk,hv⟩ := choose_attained (total_ne hn s J)
  obtain ⟨p,_,h,hp⟩ := out_attain paths hn s.hor.toNNReal (k+s.cut.2)
  have he := WithBot.coe_injective (hp.symm.trans hk)
  refine ⟨p,c,h.1,?_,by rw [he]; exact hv.symm⟩
  rw [Starts,h.2.1,add_sub_cancel_right]
  exact ho

def Wins (s : System) (l : ℤ) (J : Bool) (g : History) : Prop :=
  ∃ c, Whole (inserted s l) s.hor.toNNReal g ∧ Starts s J g c ∧
    ((c+pay g:ℝ):WithBot ℝ) = total s J (inserted s l)

lemma wins_exist (paths : UprightPaths.{u}) (hs : Admissible s) (l : ℤ) (J : Bool) :
    ∃ g, Wins s l J g := total_attain paths (good_inserted hs l) s J

end TetrominoDeposition.Sh.Upright.Windows
