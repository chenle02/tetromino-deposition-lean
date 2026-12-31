/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.FiniteReassignmentTarget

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

def chosen (L : ℕ) [NeZero L] (n : Counts) : ℕ → ZMod L := Ring.anchor (Ring.sites L n)

def combined (L : ℕ) [NeZero L] (n : Counts) : Time → ℕ := Ring.total (Ring.sites L n)

lemma key_fires (hn : regular n) (hr : ring n i.val u) :
    keyAt (chosen L n) (Ring.prior (Ring.sites L n) u) = ((i.val:ℤ),leftLim (n i.val) u) := by
  obtain ⟨s,_,hs⟩ := Ring.earlier_vector L hn hr.1
  have he : Ring.total (Ring.sites L n) s = Ring.prior (Ring.sites L n) u :=
    Finset.sum_congr rfl fun b _ => hs b
  have hc := Ring.histogram hn s i
  rw [he,hs i,open_read (x:=Ring.sites L n i) (hn i.val).1 (hn i.val).2.1] at hc
  unfold keyAt chosen
  rw [Ring.anchor_jump (i:=i) hn hr]
  exact Prod.ext rfl hc.symm

lemma key_time (hn : regular n) (hk : k < combined L n t) :
    let z := keyAt (chosen L n) k
    z.1 ∈ blockSites L ∧ z.2 < n z.1 t ∧ Ring.prior (Ring.sites L n) (stamp n t z) = k := by
  obtain ⟨u,hu,i,hr,rfl⟩ := Ring.jump_of_rank (L:=L) hn hk
  rw [key_fires (i:=i) hn hr]
  obtain ⟨hl,he⟩ := arrival_of_ring hn hr hu
  exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),hl,congrArg (Ring.prior _) he⟩

lemma key_time_order (hn : regular n) (h : j < k) (hk : k < combined L n t) :
    stamp n t (keyAt (chosen L n) j) < stamp n t (keyAt (chosen L n) k) := by
  obtain ⟨u,hu,i,hr,he⟩ := Ring.jump_of_rank (L:=L) hn (h.trans hk)
  obtain ⟨v,hv,b,hs,hf⟩ := Ring.jump_of_rank (L:=L) hn hk
  rw [← he,← hf,key_fires (i:=i) hn hr,key_fires (i:=b) hn hs]
  change arrival n _ t _ < arrival n _ t _
  rw [(arrival_of_ring hn hr hu).2,(arrival_of_ring hn hs hv).2]
  rcases lt_trichotomy u v with hlt|rfl|hlt
  · exact hlt
  · omega
  have hl := Ring.total_le_prior (L:=L) hn hlt
  rw [Ring.total_jump (i:=b) hn hs] at hl
  omega

end Competition

end TetrominoDeposition.Cell
