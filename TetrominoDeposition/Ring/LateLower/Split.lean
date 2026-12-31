/-
Le Chen. Reading the whole marked word across two block boundaries. Book L:rc-late, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.LateLower.Window

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Late

open Graphical Lift Returns
attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]

/-- Only regularity is needed to concatenate. The shortfall events
themselves will stay on the original slice variables. -/
lemma split_output (hm : MarkedClocks α P N M) (z : Option (ZMod L))
    {t a b u : Time} (hta : t ≤ a) (hab : a ≤ b) (hbu : b ≤ u) :
    let W := window L N M
    output z N M t u =ᵐ[P] fun ω => BlockReplace.height z (W t a ω) (W a b ω) (W b u ω) := by
  intro W
  filter_upwards [regular_ae hm.1] with ω hn
  simp only [output,W,window,BlockReplace.height]
  rw [slice_append L hn (M ω) (hta.trans hab) hbu,slice_append L hn (M ω) hta hab,
    run_append,run_append]

end TetrominoDeposition.Ring.Late
