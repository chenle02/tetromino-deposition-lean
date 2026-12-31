/-
Finite facts about the 40 marked pieces. These tests reduce in the
kernel, including all exposed-side choices of the edge-first rule.
-/
module

public import TetrominoDeposition.Graphical.Cover

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Graphical

lemma readers_range {g : Mark} {c : ℤ} (hc : c ∈ readers g) : c ∈ Finset.Icc (-1 : ℤ) 4 :=
  (Finset.mem_filter.mp hc).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma floor_reader : ∀ g : Mark, ∃ c ∈ readers g, cost g c = 0 := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma marked_offsets : ∀ g : Mark, ∀ j ∈ footprint g,
    (rows g j).Nonempty ∧ j ∈ readers g ∧ cost g j ≤ (rows g j).sup id ∧
    ∀ c ∈ readers g, -1 ≤ weight g j c ∧ weight g j c ≤ 4 := by
  decide

end TetrominoDeposition.Graphical
