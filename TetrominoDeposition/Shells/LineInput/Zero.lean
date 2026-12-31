/-
Le Chen. At most two actions at zero, with either or both omitted. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.LineInput.Ahead

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.LineInput

open Graphical

open CuttingPlanarity
variable {n m : Counts} {k l : Cell.Bits} {X : Cell.AxisZ} {o : ZeroOption} {i : ℤ}
  {a b : Layer} {d : Decision}

lemma progress (hd : d ∈ candidates X o a b i) : a < d.post := by
  obtain ⟨_,_,x,hx,hr⟩ := hd
  exact hx.trans_lt (required_gap hr).2.2.1

lemma into_middle {x : Layer} (h : before 0 < x) : between ≤ x := by
  rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨h,h'⟩
  · exact Prod.Lex.toLex_le_toLex.mpr (.inl h)
  · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨h,h'⟩)

lemma past_middle {x : Layer} (h : between < x) : after 0 ≤ x := by
  rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨h,h'⟩
  · exact Prod.Lex.toLex_le_toLex.mpr (.inl h)
  · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨h,h'⟩)

/-- Any two recorded decisions from the first zero layer reach at least
the last one. This also admits implicit identities, or no option at all. -/
lemma from_zero (hn : regular n) (hm : regular m) (he : Cell.exactDepth n)
    (ha : before 0 ≤ a) : (paths (pair n m k l) o a b i).Finite := by
  apply finite_node (regular_pair hn hm)
  intro d hd
  have hmid := into_middle (ha.trans_lt (progress hd))
  apply finite_node (regular_pair hn hm)
  intro e hq
  exact after_zero hn hm he (past_middle (hmid.trans_lt (progress hq)))

end TetrominoDeposition.Shells.LineInput
