/-
Le Chen. A mark for each jump of a common or private clock. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ColourCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {M : ℕ} [NeZero M] {n : Counts} {t : Time} {i : ZMod M}

lemma colour_rings (hn : regular n) (hr : ring n i.val t) (b : Cell.Bits) (e : Bool) :
    ring (Cell.stream e n b) i.val t ↔
      colourRanks M n b (prior (sites M n) t) = (i,e) := by
  rw [Cell.stream_ring hn,colour_at (i := i) hn hr]
  simp only [hr,true_and,Prod.mk.injEq]

lemma colour_label (hn : regular n) (hr : ring n i.val t) (b : Cell.Bits) (e : Bool)
    (u : JarRows M) (he : ring (Cell.stream e n b) i.val t) :
    (choices n b u (prior (sites M n) t)).2 =
      u ((i,e),leftLim (Cell.stream e n b i.val) t) := by
  have h := (colour_rings (i := i) hn hr b e).mp he
  simp only [choices,readRow,earlier,h,colour_count,prior_rank hn hr.1,
    Cell.stream_left hn b e hr.1]

def channel (p : Sources M) : ℤ × Bool := (p.1.val,p.2)

lemma channel_inj (M : ℕ) [NeZero M] : Injective (channel (M := M)) := by
  intro p q he
  simp only [channel,Prod.mk.injEq,Int.ofNat_inj,(ZMod.val_injective M).eq_iff] at he
  exact Prod.ext he.1 he.2

end TetrominoDeposition.Ring
