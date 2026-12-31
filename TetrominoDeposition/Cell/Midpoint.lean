/-
Le Chen. Finite-time bias for one cell on the line. Book, Chapters 4 and 14.
-/
module

public import TetrominoDeposition.Cell.DeficitTarget
public import TetrominoDeposition.Cell.ConcentrationClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {M : Ω → Marks}
  {u U θ D : ℝ} {z : ℤ} {s t : Time}

def joinSites (z : ℤ) (r : ℕ) := Finset.Icc (z-r) (z+r)

lemma joinSites_card (z : ℤ) (r : ℕ) : (joinSites z r).card = 2*r+1 := by
  rw [joinSites,Int.card_Icc]
  omega

lemma join_leg {n : Counts} {m : Marks} {x : ℤ} {p : ℝ}
    (hn : good n) (hd : exactDepth n) (hl : leg n m t (t+t) x z u p) :
    let w := moveWindow t (initialWindow t)
    x ∈ joinSites z (inputRadius (initialWindow t) z (resumeAt t (n,m))) ∧
      p ≤ lineScore n m z w .output u := by
  intro w
  have hw : w.val.1 = t := add_zero _
  have h' : leg n m w.val.1 w.val.2 x z u p := by rw [hw]; exact hl
  refine ⟨?_,h'.to_output (v:=w) hn hd⟩
  obtain ⟨q,hq,_⟩ := h'
  obtain ⟨a,_,cs,h⟩ := optimal_weight hn w.property
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hq))
  have hx := abs_le.mp ((radius_spec hn hd w z m).1 cs x a h)
  rw [radius_move hn,joinSites,Finset.mem_Icc]
  change z-(inputRadius w z (n,m):ℤ) ≤ x ∧ x ≤ z+(inputRadius w z (n,m):ℤ)
  omega

lemma score_midpoint {n : Counts} (hn : good n) (hd : exactDepth n)
    (m : Marks) (t : Time) (u : ℝ) (z : ℤ) :
    ∃ x ∈ joinSites z (inputRadius (initialWindow t) z (resumeAt t (n,m))),
      lineScore n m z (initialWindow (t+t)) .output u ≤
        lineScore n m x (initialWindow t) .output u +
          lineScore n m z (moveWindow t (initialWindow t)) .output u := by
  obtain ⟨x,p,q,hp,hq,h⟩ :=
    (winning_leg hn hd m (initialWindow (t+t)) z .output u).cut (s:=t) (t:=t) hn
  obtain ⟨hx,he⟩ := join_leg hn hd (z:=z) hq
  exact ⟨x,hx,h.trans (add_le_add (hp.to_output (v:=initialWindow t) hn hd) he)⟩

end TetrominoDeposition.Cell
