/-
Le Chen. Filter the upper proposals and duplicate each surviving lower letter. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.Lift.Proposals
public import TetrominoDeposition.Ring.Lift.Duplicate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

variable {L : ℕ} [NeZero L] {n : Counts} {T u s : Time}

lemma Cut.restrict (h : Cut (2*L) n T u s) : Cut L n T u s := by
  refine ⟨h.lt,h.le,?_,?_⟩
  · exact fun i => by simpa only [lower_val] using h.before (lower i)
  · exact fun i => by simpa only [lower_val] using h.after (lower i)

lemma Cut.skip_upper (h : Cut (2*L) n T u s) (hn : regular n)
    {i : ZMod (2*L)} (hi : ring n i.val u) (hu : L ≤ i.val) :
    total (sites L n) T = total (sites L n) s := by
  apply Finset.sum_congr rfl
  intro j _
  have hne : (j.val : ℤ) ≠ i.val := by have := j.val_lt; omega
  exact ((h.restrict.after j).symm.trans (((hn i.val).2.2.2.2 u hi).2 _ hne)).trans
    (h.restrict.before j).symm

lemma lower_zero (hz : total (sites (2*L) n) T = 0) : total (sites L n) T = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have h : sites (2*L) n (lower i) T ≤ total (sites (2*L) n) T :=
    Finset.single_le_sum (f:=fun j => sites (2*L) n j T) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  simpa only [sites,lower_val] using Nat.eq_zero_of_le_zero (h.trans_eq hz)

lemma active_lower (h : Cut (2*L) n T u s) (hn : regular n)
    {i : ZMod (2*L)} (hi : ring n i.val u) (hl : i.val < L) (b : Cell.Bits) :
    doubled (word L n b T) = doubled (word L n b s) ++
      emit univ ((i,false),Cell.cell (b (i.val,leftLim (n i.val) u))) := by
  let j : ZMod L := i.val
  have hj : j.val = i.val := ZMod.val_natCast_of_lt hl
  have he : lower j = i := ZMod.val_injective _ ((lower_val j).trans hj)
  have hr : ring n j.val u := by rwa [hj]
  rw [h.restrict.word_eq hn hr,doubled_last]
  simp [emit,(first_iff i).mpr hl,he,hj]

lemma common_batch (L : ℕ) [NeZero L] (hn : regular n) (b : Cell.Bits) (T : Time) :
    batch (2*L) false n b (total (sites (2*L) n) T) = doubled (word L n b T) := by
  generalize hk : total (sites (2*L) n) T = k
  induction k generalizing T with
  | zero => simp [word,lower_zero hk,doubled,batch,fill]
  | succ k ih =>
    obtain ⟨u,s,h,i,hi⟩ := last_cut hn (show 0 < total (sites (2*L) n) T by omega)
    have hs := Nat.succ.inj ((h.total_eq hn hi).symm.trans hk)
    rw [← hk,h.batch_eq hn hi,hs,ih s hs]
    by_cases hl : i.val < L
    · exact (active_lower h hn hi hl b).symm
    · have he := h.skip_upper hn hi (le_of_not_gt hl)
      have hm := mt (first_iff i).mp hl
      simp [emit,hm,word,he]

end TetrominoDeposition.Ring.Lift
