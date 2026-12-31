/-
Le Chen. Attainment of the infimum for strict exceedance. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyQuantileTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages.ScoreSupply

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {p r u δ B : ℝ}

/-- Thresholds descending to their infimum give an increasing union of
strict tail events. This argument allows a jump at the limiting threshold. -/
lemma least_threshold {P : Measure Ω} [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (δ : ℝ) (hl : BddBelow {x : ℝ | P.real {ω | x < Y ω} ≤ δ})
    (hu : {x : ℝ | P.real {ω | x < Y ω} ≤ δ}.Nonempty) :
    let A := {x : ℝ | P.real {ω | x < Y ω} ≤ δ}
    IsLeast A (sInf A) := by
  intro A
  refine ⟨?_, fun _ hx => csInf_le hl hx⟩
  obtain ⟨v,hv,ht,hm⟩ := exists_seq_tendsto_sInf hu hl
  let E := fun n => {ω | v n < Y ω}
  have he : Monotone E := fun _ _ h _ hw => lt_of_le_of_lt (hv h) hw
  have hs : {ω | sInf A < Y ω} ⊆ ⋃ n, E n := by
    intro ω hw
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show sInf A < Y ω from hw))).exists
    exact mem_iUnion.mpr ⟨n,hn⟩
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iUnion_atTop (μ := P) he)
  exact (measureReal_mono hs).trans (le_of_tendsto ht' (Eventually.of_forall hm))

end TetrominoDeposition.Ages.ScoreSupply
