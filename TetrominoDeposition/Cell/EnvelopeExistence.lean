/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.EnvelopeInfimum
public import TetrominoDeposition.Cell.RegularizedEnvelope
public import TetrominoDeposition.Cell.ScorePowerTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {v : ℝ → ℝ} {a w x y s r δ τ q C K D R : ℝ} {t : Time}

lemma usable_nonempty (h : MarkedClocks α P N M) (hα : 0 < (α:ℝ))
    (hH : H.Valid) (ha : 0 < a) (hq : 0 < q) :
    (usable P N M H a q).Nonempty := by
  obtain ⟨C,hC,hb⟩ := score_power_tail h hα ha hH.hδ hq
  let K := max 1 (C/H.ζ)
  have hl : 1 ≤ K := le_max_left _ _
  have hk : C ≤ K*H.ζ := (div_le_iff₀ hH.hζ).mp (le_max_right _ _)
  refine ⟨K,hl,?_⟩
  intro t ht w hw z x hx
  have hf := envelope_long (change_constant hH hl) ht hw hk (velocity P N (marks ∘ M)) x
  have hu := zero_lt_one.trans_le (long_one hH.hδ ht)
  exact (hb t ht w hw z x hx).trans (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right hf hx.le) hq.le)

end Chord

end TetrominoDeposition.Cell
