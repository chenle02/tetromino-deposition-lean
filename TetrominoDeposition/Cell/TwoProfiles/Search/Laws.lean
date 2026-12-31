/-
Le Chen. The law of the catalogue of marked clocks: the cut law, translation invariance, and
the joint law with an independent coin. Book, Chapter 15 ("independent pairs by translation
and fresh clocks").
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.PathMoment
public import TetrominoDeposition.Cell.RestartInputs
public import TetrominoDeposition.Cell.SpatialLaw
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-- The catalogue read from marked clocks. -/
def catOf (N : Ω → Counts) (M : Ω → Bits) (ω : Ω) : Catalogue := (N ω, marks (M ω))

omit [IsProbabilityMeasure P] in
lemma cat_meas (hm : MarkedClocks α P N M) : Measurable (catOf N M) :=
  hm.1.1.prodMk (marks_meas.comp hm.2.1)

/-- The catalogue law. -/
abbrev catLaw (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) : Measure Catalogue :=
  P.map (catOf N M)

lemma catLaw_prob (hm : MarkedClocks α P N M) : IsProbabilityMeasure (catLaw P N M) :=
  (Measure.isProbabilityMeasure_map_iff (cat_meas hm).aemeasurable).mpr inferInstance

/-- The stopped part at a is independent of the resumed part, which has the
catalogue law. -/
lemma catLaw_cut (hm : MarkedClocks α P N M) (a : Time) :
    (catLaw P N M).map (cutPair a) =
      ((catLaw P N M).map (atCut a)).prod (catLaw P N M) := by
  have h := cut_joint (cell_inputs hm) a
  simp only at h
  have e : recordOf N (marks ∘ M) = catOf N M := rfl
  rw [e] at h
  rw [Measure.map_map (cutPair_meas a) (cat_meas hm),
    Measure.map_map (atCut_meas a) (cat_meas hm)]
  exact h

/-- The catalogue law is translation invariant. -/
lemma catLaw_shift (hm : MarkedClocks α P N M) (d : ℤ) :
    (catLaw P N M).map (shiftCat d) = catLaw P N M := by
  rw [Measure.map_map (shiftCat_meas d) (cat_meas hm)]
  exact (catalogue_input_shift (cell_inputs hm) d).map_eq

/-- With the coins of the enlarged space, the catalogue and the k-th coin have
the product law. -/
lemma cat_coin_preserving (hm : MarkedClocks α P N M) (k : ℕ) :
    MeasurePreserving (fun p : Ω × (ℕ → ℝ) => (catOf N M p.1, p.2 k)) (P.prod coins)
      ((catLaw P N M).prod coinLaw) := by
  have : IsProbabilityMeasure (catLaw P N M) := catLaw_prob hm
  have h1 : MeasurePreserving (catOf N M) P (catLaw P N M) := ⟨cat_meas hm, rfl⟩
  exact h1.prod (eval_preserving coinLaw k)

end TetrominoDeposition.Cell.TwoProfiles
