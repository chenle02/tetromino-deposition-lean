/-
Le Chen. Input-side search with offset zero for the occupied anchor. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.LineInput.Advance

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.LineInput

open Graphical

variable {n m : Counts} {k l : Cell.Bits} {X : Cell.AxisZ} {o : ZeroOption} {i : ℤ}
  {a b : Layer} {d : Decision}

lemma advance_shorter {s : Time} {j : ℕ} (hn : regular n) (ha : after (s : ℝ) ≤ a)
    (hd : d ∈ candidates (pair n m k l) o a b i)
    (hk : ¬ Cell.ahead n (time b).toNNReal moves {0} (j+1) i s) :
    ∃ r : Time, after (r : ℝ) ≤ d.post ∧
      ¬ Cell.ahead n (time b).toNNReal moves {0} j (i+d.move) r := by
  obtain ⟨r,hr,hf,he⟩ := advance hn ha hd
  refine ⟨r,he.symm.le,fun h => hk ?_⟩
  rw [Cell.ahead]
  exact ⟨r,hr,0,by simp,by simpa using hf,d.move,offset hd.1,by simpa using h⟩

lemma finite_ahead (hn : regular n) (hm : regular m) (j : ℕ) {s : Time}
    (ha : after (s : ℝ) ≤ a) (hk : ¬ Cell.ahead n (time b).toNNReal moves {0} (j+1) i s) :
    (paths (pair n m k l) o a b i).Finite := by
  induction j generalizing a i s with
  | zero =>
    apply finite_node (regular_pair hn hm)
    intro d hd
    obtain ⟨r,_,he⟩ := advance_shorter hn ha hd hk
    exact (he trivial).elim
  | succ j ih =>
    apply finite_node (regular_pair hn hm)
    intro d hd
    obtain ⟨r,hr,he⟩ := advance_shorter hn ha hd hk
    exact ih hr he

lemma after_zero (hn : regular n) (hm : regular m) (he : Cell.exactDepth n)
    (ha : after 0 ≤ a) : (paths (pair n m k l) o a b i).Finite := by
  let f := Cell.seek .input n moves {0} 0 (time b).toNNReal i
  have h : ¬ f (Cell.extent f + 1) := by
    intro h
    exact Nat.not_succ_le_self _ ((he .input moves {0} 0 _ bot_le i _).mp h)
  exact finite_ahead (s := 0) hn hm (Cell.extent f) ha h

end TetrominoDeposition.Shells.LineInput
