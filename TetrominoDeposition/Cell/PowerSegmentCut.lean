/-
Le Chen. L:power-segment, the cut at time t − r: the flat height dominates every passage
followed from the earlier profile. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerSegmentMotion
public import TetrominoDeposition.Cell.IncrementPricesShared

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical Traced

namespace Traced

variable {n : Counts} {b : Marks} {s t : Time} {z i q : ℤ}

/-- A passage from (s, z) to (t, i), continued from the profile at time s,
stays below the profile at time t. Hypothesis (a) of `not_strayed`. -/
theorem passage_le_flow (hn : good n) (h : Profile ℝ) (hst : s ≤ t)
    (hq : passage n b s t z i = (q : WithBot ℤ)) :
    flow realStep n b 0 h s z + q ≤ flow realStep n b 0 h t i := by
  obtain ⟨q', hq', cs, hcs⟩ := optimal_weight hn hst (by rw [hq]; exact WithBot.coe_ne_bot)
  have e : q' = q := by
    have := hq'.symm.trans hq
    exact_mod_cast this
  subst e
  have hg := profile_max (b := b) (s := s) (t := t) (y := i) hn (flow realStep n b 0 h s)
  have hc : flow realStep n b s (flow realStep n b 0 h s) t i = flow realStep n b 0 h t i :=
    congrFun (flow_comp reads_real hn b h (bot_le : (0:Time) ≤ s) hst).symm i
  have := hg.2 (mem_image_of_mem (offer (flow realStep n b 0 h s)) (show (cs, z, q') ∈ routes n b s t i from hcs))
  rw [hc] at this
  exact this

end Traced

end TetrominoDeposition.Cell
