/-
Le Chen. The board, the cut and the remaining scores of the line, read from the clock field in
a large box. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementLine
public import TetrominoDeposition.Cell.IncrementPricesShort

@[expose] public section
noncomputable section

open Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {s t : Time} {Λ : Finset ℤ} {J : List Key}

/-- The original pair and the cut of a box race are those of the ordinary run
on the ordinary letters. -/
lemma ordinary_fold (d : ℤ) (L : ℕ) (w : List Launch) : ∀ p p' : Race,
    p.original = p'.original → p.cut = p'.cut →
    (w.foldl (boxSend d L) p).original =
        (((keepOrdinary w).map fun z => ((some z.1 : Option ℤ),z.2)).foldl send p').original ∧
      (w.foldl (boxSend d L) p).cut =
        (((keepOrdinary w).map fun z => ((some z.1 : Option ℤ),z.2)).foldl send p').cut := by
  induction w with
  | nil => intro p p' ho hc; exact ⟨ho,hc⟩
  | cons z w ih =>
    intro p p' ho hc
    rcases z with ⟨_|i,e⟩
    · have e₁ : keepOrdinary ((none,e) :: w) = keepOrdinary w := rfl
      rw [List.foldl_cons, e₁]
      exact ih _ p' ho hc
    · have e₁ : keepOrdinary ((some i,e) :: w) = (i,e) :: keepOrdinary w := rfl
      rw [List.foldl_cons, e₁, List.map_cons, List.foldl_cons]
      refine ih _ _ ?_ ?_
      · change act p.original i e = act p'.original i e
        rw [ho]
      · change nextCut (score p.original) p.cut i e = nextCut (score p'.original) p'.cut i e
        rw [ho, hc]

/-- The launches of a box on (0, t], split at the time s. -/
def fsplit (x : ClockField) (Λ : Finset ℤ) (s t : Time) (p : List SKey × List SKey) : Prop :=
  listed x Λ t (p.1 ++ p.2) ∧ (∀ w ∈ p.1, s < tstamp x t w) ∧ ∀ w ∈ p.2, tstamp x t w ≤ s

lemma fsplit_of_schedule (hn : regular n) (hst : s ≤ t) (B : Bits) (hJ : schedule n Λ s t J) :
    ∃ K, schedule n Λ 0 s K ∧
      fsplit (fieldOf n B) Λ s t (J.map (streamKey n B t),K.map (streamKey n B t)) := by
  obtain ⟨K,hK,_⟩ := schedule_exists hn 0 s Λ
  have hj := schedule_join hn hst hJ hK
  have hl := listed_of_schedule hn B hj
  rw [List.map_append] at hl
  refine ⟨K,hK,hl,fun w hw => ?_,fun w hw => ?_⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.1 hw
    have hz' := (hJ.1 z).1 hz
    rw [(streamKey_spec hn B hz'.2.2).2, stamp_gt_iff hn hz'.2.2]
    exact hz'.2.1
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.1 hw
    have hz' := (hK.1 z).1 hz
    have hzt : z.2 < n z.1 t := hz'.2.2.trans_le ((hn z.1).2.1 hst)
    rw [(streamKey_spec hn B hzt).2]
    by_contra hc
    exact absurd hz'.2.2 (not_lt.2 ((stamp_gt_iff hn hzt).1 (not_le.1 hc)))

/-- In a large box the board and the cut of the line are read from the field. -/
theorem field_race (hn : good n) (hst : s ≤ t) (B : Bits) (y : ℤ) (hy : 1 ≤ y) (a : ℤ) :
    ∀ᶠ q : ℕ in atTop, ∃ p, fsplit (fieldOf n B) (Finset.Ico (-q : ℤ) (q+1)) s t p ∧
      score (ordinaryRun y ((a:ℝ) - 0*y) (sletters p.1)).original =
        IncrementSupply.joint n (marks B) t s y a ∧
      cutOf y a p.1 = IncrementSupply.cut n (marks B) t s y a := by
  filter_upwards [race_line hn hst B y hy a] with q hq
  obtain ⟨J,hJ,hK⟩ := ordinary_box (-q : ℤ) (2*q+2) hn.1 B s t
  have e : (-q : ℤ) + ((2*q+2 : ℕ) : ℤ) - 1 = q+1 := by push_cast; ring
  rw [e] at hJ
  obtain ⟨K,_,hf⟩ := fsplit_of_schedule hn.1 hst B hJ
  have ho := ordinary_fold (-q : ℤ) (2*q+2) (boxWord (-q : ℤ) (2*q+2) n B s t)
    (runPair y 0 a) (runPair y 0 a) rfl rfl
  rw [hK] at ho
  refine ⟨_,hf,?_,?_⟩
  · rw [sletters_key, ← hq.1]
    exact congrArg score ho.1.symm
  · rw [cutOf, sletters_key, ← hq.2.1]
    exact ho.2.symm

/-- In a large box the remaining score of the line is read from the field. -/
theorem field_rest (hn : good n) (B : Bits) (s : Time) (j : ℤ) :
    ∀ᶠ q : ℕ in atTop, ∃ V, listed (fieldOf n B) (Finset.Ico (-q : ℤ) (q+2)) s V ∧
      ((sletters V).foldr readRow flat) j = IncrementSupply.rest n (marks B) s j := by
  filter_upwards [(rest_line hn B s j).2] with q hq
  obtain ⟨K,hK,e⟩ := raw_schedule hn.1 (-q : ℤ) (2*q+2) B s
  have e' : (-q : ℤ) + ((2*q+2 : ℕ) : ℤ) = q+2 := by push_cast; ring
  rw [e'] at hK
  refine ⟨_,listed_of_schedule hn.1 B hK,?_⟩
  rw [sletters_key, e, ← hq]
  rfl

end Competition

end TetrominoDeposition.Cell
