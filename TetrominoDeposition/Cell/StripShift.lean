/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripSquaresTarget
public import TetrominoDeposition.Cell.StripRevelationClosure
public import TetrominoDeposition.Cell.SpatialLaw
public import TetrominoDeposition.Cell.SlideBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

abbrev byStrips (W : ℕ) (j : ℤ) := moveRows (-(j*(W:ℤ)))

def StripInvariant (μ : Measure Catalogue) (W : ℕ) : Prop :=
  ∀ j, MeasurePreserving (byStrips W j) μ μ

lemma strips_invariant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}
    {N : Ω → Counts} {M : Ω → Bits} (hc : MarkedClocks α P N M) (W : ℕ) :
    StripInvariant (P.map fun ω => (N ω, marks (M ω))) W := by
  intro j
  refine ⟨move_rows_meas _,?_⟩
  exact (Measure.map_map (move_rows_meas (-(j*(W:ℤ)))) (record_meas (cell_inputs hc))).trans
    (catalogue_input_shift (cell_inputs hc) _).map_eq

lemma take_by_strips (W : ℕ) (i j : ℤ) (x y : Catalogue) :
    byStrips W j (takeRows (throughStrip W i) x y) =
      takeRows (throughStrip W (i-j)) (byStrips W j x) (byStrips W j y) := by
  have h (a : ℤ) : a+j*(W:ℤ) ∈ throughStrip W i ↔ a ∈ throughStrip W (i-j) := by
    simp only [throughStrip,mem_Iio,add_mul,sub_mul]
    omega
  apply Prod.ext
  · funext a
    simp only [byStrips,moveRows,shift,takeRows,neg_neg]
    split_ifs <;> grind
  funext p
  simp only [byStrips,moveRows,shiftMarks,takeRows,neg_neg]
  split_ifs <;> grind

omit [IsProbabilityMeasure μ] in
lemma read_by_strips (hs : StripInvariant μ W) (hx : Measurable X) (i j : ℤ)
    (x : Catalogue) :
    rowMean μ (throughStrip W i) (X ∘ byStrips W j) x =
      rowMean μ (throughStrip W (i-j)) X (byStrips W j x) := by
  let S := throughStrip W (i-j)
  have hm : Measurable (fun y => X (takeRows S (byStrips W j x) y)) :=
    hx.comp ((select_meas S).comp (measurable_const.prodMk measurable_id))
  simp only [rowMean,comp_apply,take_by_strips]
  exact (ramp_pull (hs j) hm.aemeasurable).integral_eq

end Chord

end TetrominoDeposition.Cell
