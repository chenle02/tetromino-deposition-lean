/-
Le Chen. Control a sticky launch by the two adjacent slopes, and conversely. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.CellVariation
public import TetrominoDeposition.Ring.GainBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L]

def gainAt (h : Surface L) (a : Letter L) : ℝ :=
  massHeight (launch h a) - massHeight h

lemma gain_cell (hL : 3 ≤ L) (h : Surface L) (e : Bool) (i : ZMod L) :
    gainAt h (i, Cell.cell e) =
      (if e then max (h i + 1) (max (h (i-1)) (h (i+1))) else h i + 1) - h i := by
  unfold gainAt massHeight
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [single_cell hL]
  · exact fun x _ hn => sub_eq_zero.mpr (cell_off i e h x hn)
  · simp

lemma edge_gain (hL : 3 ≤ L) (h : Surface L) :
    cyclicVar h ≤ 2 * ∑ i, gainAt h (i, Cell.cell true) := by
  let g i := gainAt h (i,Cell.cell true)
  have hh (i : ZMod L) : |h (i+1) - h i| ≤ g i + g (i+1) := by
    simp only [g,gain_cell hL,ite_true,add_sub_cancel_right]
    have h₁ := le_max_left (h i+1) (max (h (i-1)) (h (i+1)))
    have h₂ := le_max_left (h (i+1)+1) (max (h i) (h (i+1+1)))
    have h₃ := (le_max_right (h (i-1)) (h (i+1))).trans
      (le_max_right (h i+1) _)
    have h₄ := (le_max_left (h i) (h (i+1+1))).trans (le_max_right (h (i+1)+1) _)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i).trans_eq ?_
  have hs : (∑ i, g (i+1)) = ∑ i, g i := Equiv.sum_comp (Equiv.addRight 1) g
  rw [Finset.sum_add_distrib,hs,two_mul]

lemma gain_edge (hL : 3 ≤ L) (h : Surface L) :
    (∑ i, gainAt h (i, Cell.cell true)) ≤ (L:ℝ) + 2 * cyclicVar h := by
  let d (i : ZMod L) := |h (i+1) - h i|
  have hh (i : ZMod L) : gainAt h (i,Cell.cell true) ≤ 1 + d (i-1) + d i := by
    simp only [d,gain_cell hL,ite_true,sub_add_cancel]
    rw [sub_le_iff_le_add]
    have ha := abs_nonneg (h i - h (i-1))
    have hb := abs_nonneg (h (i+1) - h i)
    have hc := neg_le_abs (h i - h (i-1))
    have hd := le_abs_self (h (i+1) - h i)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i).trans_eq ?_
  have hs : (∑ i, d (i-1)) = ∑ i, d i := by
    simp only [sub_eq_add_neg]
    exact Equiv.sum_comp (Equiv.addRight (-1)) d
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hs,Finset.sum_const,
    Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one,add_assoc,← two_mul]
  rfl

end TetrominoDeposition.Ring
