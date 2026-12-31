/-
Clock exchanges in the book follow the all-sticky draft directed by James Stephens, Section
28, and the planar FPP-fluctuations argument.
-/
module

public import TetrominoDeposition.Cell.StoredSplice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

def stored (N : Ω → Counts) (B : Ω → Bits) := storeField ∘ clocksOf N B

omit [IsProbabilityMeasure P] in
lemma stored_meas (h : MarkedClocks α P N B) : Measurable (stored N B) :=
  store_meas.comp (clocks_meas h)

lemma halfSwap_law (h : MarkedClocks α P N B) (b : Horizon) :
    let Q := P.map (stored N B)
    MeasurePreserving (halfSwap b) (Q.prod Q) (Q.prod Q) := by
  have m := clocks_meas h
  have ms := stored_meas h
  let Q := P.map (clocksOf N B)
  have hq : MeasurePreserving (clocksOf N B) P Q := ⟨m,rfl⟩
  have he : MeasurePreserving storeField Q (P.map (stored N B)) :=
    ⟨store_meas,Measure.map_map store_meas m⟩
  have ha := ((he.prod he).comp (raw_law h b)).comp (hq.prod hq)
  have hh : MeasurePreserving (halfSwap b ∘ Prod.map (stored N B) (stored N B))
      (P.prod P) ((P.map (stored N B)).prod (P.map (stored N B))) := by
    apply ha.congr ((halfSwap_meas b).comp (ms.prodMap ms))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (field_paths h),
      Measure.quasiMeasurePreserving_snd.ae (field_paths h)] with z hx hy
    exact half_stored b hx hy
  refine ⟨halfSwap_meas b,?_⟩
  rw [Measure.map_prod_map P P ms ms,Measure.map_map (halfSwap_meas b) (ms.prodMap ms)]
  exact hh.map_eq.trans (Measure.map_prod_map P P ms ms)

end TetrominoDeposition.Cell
