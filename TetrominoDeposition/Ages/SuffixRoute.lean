/-
Le Chen. Shortening a suffix without losing the maximizing route. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SlabSuffix

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages

open Graphical Cell

variable {n : Counts} {b : Marks} {s t : Time} {w : Set Time}
  {x y k : ℤ} {cs : List ℤ}

/-- The left boundary is open. Move it to the right less than the distance
to the first launch used by this finite route. -/
lemma suffix_route (h : Route n b s y w cs x k) (hw : w ⊆ Ioi s) :
    ∃ d > s, ∀ a ∈ Ico s d, Route n b a y (w ∩ Ioi a) cs x k := by
  induction h with
  | stop no =>
    exact ⟨s+1,lt_add_one _,fun _ _ => .stop (fun v hv => no v hv.1)⟩
  | @step y w u i g c rest x k hu fire hit last read tail ih =>
    obtain ⟨d,hd,hs⟩ := ih (fun _ hv => hv.1)
    refine ⟨min d u,lt_min hd (hw hu),?_⟩
    intro a ha
    obtain ⟨had,hau⟩ := lt_min_iff.mp ha.2
    refine .step ⟨hu,hau⟩ fire hit (fun v hv => last v hv.1) read ?_
    have he : Ioo s u ∩ Ioi a = Ioo a u := by
      ext v
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ha.1.trans_lt h.1,h.2⟩,h.1⟩⟩
    simpa only [he] using hs a ⟨ha.1,had⟩

/-- A shorter passage between the same sites cannot improve, since one
can first stay at the starting site at nonnegative cost. -/
lemma suffix_passage_le (hn : good n) {a : Time} (hsa : s ≤ a) (hat : a ≤ t) :
    passage n b a t x y ≤ passage n b s t x y := by
  refine le_trans ?_ (join_bound (z := x) hn hsa hat)
  exact le_add_of_nonneg_left (passage_stay hn hsa)

lemma suffix_passage (hn : good n) (hst : s ≤ t) (hk : passage n b s t x y = ↑k) :
    ∃ d > s, ∀ a ∈ Ico s d, a ≤ t → passage n b a t x y = ↑k := by
  obtain ⟨cs,h⟩ := ((passage_coe hn hst).mp hk).1
  obtain ⟨d,hd,hs⟩ := suffix_route h (fun _ hv => hv.1)
  refine ⟨d,hd,?_⟩
  intro a ha hat
  refine le_antisymm ((suffix_passage_le hn ha.1 hat).trans hk.le)
    (best_weight hn hat ⟨cs,?_⟩)
  have he : Ioc s t ∩ Ioi a = Ioc a t := by
    ext v
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ha.1.trans_lt h.1,h.2⟩,h.1⟩⟩
  simpa only [he] using hs a ha

end TetrominoDeposition.Ages
