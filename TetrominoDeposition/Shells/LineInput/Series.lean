/-
Le Chen. The output-side depth bound, followed by the two zero faces and the positive
tail. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.LineInput.Retreat

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.LineInput

open Graphical

variable {n m : Counts} {k l : Cell.Bits} {X : Cell.AxisZ} {o : ZeroOption} {i : ℤ}
  {a b : Layer} {d : Decision}

lemma retreat_shorter {w : Set Time} {j : ℕ} (hm : regular m) (hw : covers a w)
    (hd : d ∈ candidates (pair n m k l) o a b i) (hlt : d.post < before 0)
    (hk : ¬ series m 0 {0} moves (j+1) i w) :
    ∃ r : Time, covers d.post (Ioo 0 r) ∧
      ¬ series m 0 {0} moves j (i+d.move) (Ioo 0 r) := by
  obtain ⟨r,hr,hf,he⟩ := retreat hm hw hd hlt
  refine ⟨r,he,fun h => hk ?_⟩
  rw [series]
  exact ⟨r,hr,0,by simp,by simpa using hf,d.move,offset hd.1,by simpa using h⟩

lemma finite_series (hn : regular n) (hm : regular m) (he : Cell.exactDepth n)
    (j : ℕ) {w : Set Time} (hw : covers a w)
    (hk : ¬ series m 0 {0} moves (j+1) i w) : (paths (pair n m k l) o a b i).Finite := by
  induction j generalizing i a w with
  | zero =>
    apply finite_node (regular_pair hn hm)
    intro d hd
    rcases le_or_gt (before 0) d.post with h | h
    · exact from_zero hn hm he h
    obtain ⟨r,_,h0⟩ := retreat_shorter hm hw hd h hk
    exact (h0 trivial).elim
  | succ j ih =>
    apply finite_node (regular_pair hn hm)
    intro d hd
    rcases le_or_gt (before 0) d.post with h | h
    · exact from_zero hn hm he h
    obtain ⟨r,hr,hs⟩ := retreat_shorter hm hw hd h hk
    exact ih hr hs

lemma finite_pair (hn : regular n) (hm : regular m)
    (he : Cell.exactDepth n) (hf : Cell.exactDepth m) : FiniteSearch (pair n m k l) := by
  intro o a b i
  let f := Cell.seek .output m {0} moves 0 (-time a).toNNReal i
  have h : ¬ f (Cell.extent f + 1) := by
    intro h
    exact Nat.not_succ_le_self _ ((hf .output {0} moves 0 _ bot_le i _).mp h)
  exact histories_finite (finite_series hn hm he (Cell.extent f) (initial_cover a) h)

end TetrominoDeposition.Shells.LineInput
