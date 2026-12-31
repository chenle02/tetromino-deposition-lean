/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.LabelRank

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {L : ℕ} [NeZero L] {n : Counts} {t u : Time} {i : ZMod L} {j k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma key_of_site (hn : regular n) (hk : k < n i.val t) :
    ∃ j < combined L n t, keyAt (chosen L n) j = ((i.val:ℤ),k) := by
  obtain ⟨hr,he⟩ := arrival_spec hn hk
  let u := arrival n i.val t k
  refine ⟨Ring.prior (Ring.sites L n) u,?_,?_⟩
  · have hu : u ≤ t := arrival_horizon _ _ _ _
    have hl := Ring.total_mono L hn hu
    rw [Ring.total_jump (i:=i) hn hr] at hl
    exact hl
  · exact (key_fires (i:=i) hn hr).trans (congrArg (Prod.mk (i.val : ℤ)) he)

def scheduleAt (L : ℕ) [NeZero L] (n : Counts) (t : Time) : List Key :=
  ((List.range (combined L n t)).map (keyAt (chosen L n))).reverse

lemma scheduleAt_spec (L : ℕ) [NeZero L] (hn : regular n) (t : Time) :
    schedule n (blockSites L) 0 t (scheduleAt L n t) := by
  constructor
  · rintro ⟨z,k⟩
    rw [scheduleAt,List.mem_reverse,List.mem_map]
    constructor
    · rintro ⟨j,hj,he⟩
      obtain ⟨ha,hb,_⟩ := key_time (L:=L) (t:=t) hn (List.mem_range.mp hj)
      rw [he] at ha hb
      exact ⟨ha,le_trans (le_of_eq (hn z).1) (Nat.zero_le _),hb⟩
    · rintro ⟨hz,_,hk⟩
      change z ∈ blockSites L at hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨j,hj,he⟩ := key_of_site (i:=i) hn hk
      exact ⟨j,List.mem_range.mpr hj,he⟩
  · rw [scheduleAt,List.pairwise_reverse,List.pairwise_map]
    exact List.pairwise_lt_range.imp_of_mem (fun _ hk h =>
      key_time_order hn h (List.mem_range.mp hk))

lemma scheduleAt_letters (L : ℕ) [NeZero L] (n : Counts) (t : Time) (B : Bits) :
    letters B (scheduleAt L n t) =
      word (combined L n t) (labelStream (chosen L n) B) := by
  simp only [letters,scheduleAt,word,List.map_reverse,List.map_map]
  rfl

end Competition

end TetrominoDeposition.Cell
