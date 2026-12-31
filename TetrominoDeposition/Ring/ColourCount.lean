/-
Le Chen. Local ordinals of each source in chronological order. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitTarget
public import TetrominoDeposition.Ring.Ranks
public import TetrominoDeposition.Cell.ColourJumps

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {M : ℕ} [NeZero M] {n : Counts} {t : Time} {i : ZMod M}

def localRank (a : ℕ → ZMod M) (i : ZMod M) (k : ℕ) :=
  ((Finset.range k).filter fun j => a j = i).card

lemma int_earlier (a : ℕ → ZMod M) (k : ℕ) (hi : a k = i) :
    earlier (fun j => ((a j).val : ℤ)) k = localRank a i k := by
  unfold earlier localRank
  congr 1
  exact Finset.filter_congr fun j _ => by
    simp only [hi,Int.ofNat_inj,(ZMod.val_injective M).eq_iff]

lemma prior_rank (hn : regular n) (ht : 0 < t) (i : ZMod M) :
    localRank (anchor (sites M n)) i (prior (sites M n) t) = leftLim (n i.val) t := by
  obtain ⟨s,_,hs⟩ := earlier_vector M hn ht
  have he : total (sites M n) s = prior (sites M n) t := Finset.sum_congr rfl fun b _ => hs b
  rw [← he,localRank,← histogram hn,hs,Cell.open_read (x:=sites M n i)
    (hn i.val).1 (hn i.val).2.1]
  rfl

lemma colour_at (hn : regular n) (hr : ring n i.val t) (b : Cell.Bits) :
    colourRanks M n b (prior (sites M n) t) = (i,b (i.val,leftLim (n i.val) t)) := by
  have he := anchor_jump (i := i) hn hr
  simp only [colourRanks,readRow,int_earlier _ _ he,prior_rank hn hr.1,he]

lemma colour_count (n : Counts) (b : Cell.Bits) (i : ZMod M) (e : Bool) (k : ℕ) :
    ((Finset.range k).filter fun j => colourRanks M n b j = (i,e)).card =
      Cell.tally e (fun j => b (i.val,j)) (localRank (anchor (sites M n)) i k) := by
  let a := anchor (sites M n)
  induction k with
  | zero => cases e <;> simp [Cell.tally,Cell.pick,Cell.splitCount,Cell.hits,localRank]
  | succ k ih =>
    have hs : localRank a i (k+1) = localRank a i k + if a k = i then 1 else 0 := by
      unfold localRank
      by_cases he : a k = i <;> simp [Finset.range_add_one,Finset.filter_insert,he]
    rw [hs,Finset.range_add_one,Finset.filter_insert]
    by_cases he : a k = i
    · have eq : colourRanks M n b k = (i,b (i.val,localRank a i k)) := by
        change (a k,b ((a k).val,earlier (fun j => ((a j).val : ℤ)) k)) = _
        rw [int_earlier a k he,he]
      rw [ite_eq_left he,Cell.tally_step,eq]
      simp only [Prod.mk.injEq,true_and]
      split
      · rw [Finset.card_insert_of_notMem (by simp), ih]
      · rw [Nat.add_zero, ih]
    · have hh : colourRanks M n b k ≠ (i,e) := fun h => he (congrArg Prod.fst h)
      rw [ite_eq_right he,ite_eq_right hh,Nat.add_zero]
      exact ih

end TetrominoDeposition.Ring
