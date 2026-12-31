/-
Le Chen. Exact comparison between increasing records and actual scores. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ShortfallUpdate
public import TetrominoDeposition.Cell.ShortfallLow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Shortfall

variable {n : Counts} {b : Bits} {t s u : Time} {x y q i c : ℤ}
  {k : ℕ} {e : Bool} {X : ClockField} {a : ℝ} {w : Set Time} {cs : List ℤ}

lemma witness_le (hn : good n) (hd : exactDepth n)
    (h : witness (fieldOf n b) k t y q) : (q : ℝ) ≤ value n b t y := by
  induction k generalizing t y q with
  | zero =>
    change q = 0 at h
    subst q
    rw [Int.cast_zero]
    have hs := ((flow_evolves reads_real hn (marks b)).1 0 (fun _ => 0)).1.1 0 le_rfl
    refine le_trans ?_ (value_mono hn hd b y (bot_le : (0:Time) ≤ t))
    exact (congrFun hs y).symm.le
  | succ k ih =>
    obtain ⟨e,c,r,hc,_,hi,hh⟩ := h
    apply le_trans _ (pay_step hn hd hc hi)
    have he := ih hh
    rw [Int.cast_sub] at he
    exact sub_le_iff_le_add.mp he

lemma low_iff (hn : good n) (hd : exactDepth n) (I : ℤ → Prop) :
    fieldOf n b ∈ low t a I ↔ ∀ y, I y →
      lineScore n (marks b) y (initialWindow t) .output 0 ≤ a := by
  constructor
  · intro hl y hy
    rw [← value_eq hn]
    obtain ⟨p,hp,he⟩ := (profile_max (s := 0) (t := t) (b := marks b) (y := y) hn
      (fun _ => 0)).1
    have hw := record (t := t) hn.1 (show Route n (marks b) 0 y (Ioc 0 t)
      p.1 p.2.1 p.2.2 from hp) (fun _ h _ => h.2)
    unfold value
    rw [← he]
    simpa only [offer,zero_add] using hl y hy _ _ hw
  · intro hl y hy k q hw
    exact (witness_le hn hd hw).trans ((value_eq hn b t y).le.trans (hl y hy))

end Shortfall

end TetrominoDeposition.Cell
