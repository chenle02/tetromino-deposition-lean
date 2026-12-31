/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.RecordGain
public import TetrominoDeposition.Cell.RecordMass

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {U W X A D V : List (Label L)} {p : ℤ → Bool} {J : GapTag}
  {y : ℤ} {u b : ℝ} {m : ℕ}

abbrev Tags (y : ℤ) (u b : ℝ) (m : ℕ) := {J : GapTag // J.valid y u b m}

omit [MeasurableSpace Ω] in
lemma event_cover (hy : 1 ≤ y) (u b : ℝ) (m : ℕ) (U X W : Ω → List Launch) :
    {ω | priceRange y u b (U ω ++ X ω ++ W ω) ∧ shortTurn y u m (U ω) (X ω) (W ω)} =
      ⋃ J : Tags y u b m, {ω | J.val.chosen (U ω) (X ω) (W ω)} := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨hr,ht⟩
    obtain ⟨J,g,hu,hw,h⟩ := tag_cover hy hr ht
    exact ⟨⟨J,g⟩,hu,hw,h⟩
  · rintro ⟨J,hu,hw,h⟩
    change priceRange y u b _ ∧ shortTurn y u m _ _ _
    rw [hu,hw]
    exact h.event hy J.property

omit [MeasurableSpace Ω] in
lemma tags_disjoint (hy : 1 ≤ y) (u b : ℝ) (m : ℕ) (U X W : Ω → List Launch) :
    Pairwise (fun J K : Tags y u b m => Disjoint
      {ω | J.val.chosen (U ω) (X ω) (W ω)}
      {ω | K.val.chosen (U ω) (X ω) (W ω)}) := by
  intro J K ne
  apply Set.disjoint_left.mpr
  rintro ω ⟨hu,hw,h⟩ ⟨hu',hw',h'⟩
  exact ne (Subtype.ext (h.unique h' hy J.property K.property
    (hu.symm.trans hu') (hw.symm.trans hw')))

lemma GapTag.success.earned {U X W : List Launch} (g : J.success U X W)
    (hy : 1 ≤ y) (hj : J.valid y u b m) :
    J.chosen U X W ∧ roomGain y u b (U ++ X ++ W) := by
  rw [g.1,g.2.1]
  exact ⟨⟨rfl,rfl,g.2.2.hit⟩,g.2.2.gain hy hj⟩

end Competition

end TetrominoDeposition.Cell
