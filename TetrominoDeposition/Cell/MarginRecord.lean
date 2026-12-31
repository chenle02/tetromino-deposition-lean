/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.GridGainTarget
public import TetrominoDeposition.Cell.WindowGainClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {r m i : ℕ} {y j : ℤ} {u b : ℝ}

variable {U X W : List Launch} {J : GapTag} {δ : ℝ}

abbrev MarginTag (y : ℤ) (u b δ : ℝ) (m : ℕ) :=
  {J : GapTag // J.valid y u b m ∧ margin y u b δ (J.U ++ liftWord J.normal ++ J.W)}

lemma GapTag.hit.margin_iff (h : J.hit X) (y : ℤ) (u b δ : ℝ) :
    margin y u b δ (J.U ++ X ++ J.W) ↔ margin y u b δ (J.U ++ liftWord J.normal ++ J.W) := by
  have hs := h.sep.sort
  rw [h.1,h.2] at hs
  have he : suffixHeight u (J.U ++ X ++ J.W) =
      suffixHeight u (J.U ++ liftWord J.normal ++ J.W) := by
    simp only [suffixHeight,keep_add,lift_keep]
    exact (((RowEffect.refl _).append hs).append (RowEffect.refl _)).read _
  have eq (Z : List Launch) : priced y u b (keepOrdinary Z) =
      max (suffixHeight u Z 0) (suffixHeight u Z y - u*y + b) := rfl
  simp only [margin,priceRange,eq,he]

lemma GapTag.success.profit (g : J.success U X W)
    (hy : 1 ≤ y) (hj : J.valid y u b m)
    (hd : margin y u b δ (J.U ++ liftWord J.normal ++ J.W)) :
    J.chosen U X W ∧ netGain y u b δ (U ++ X ++ W) := by
  obtain ⟨hh,hg⟩ := g.earned hy hj
  have hm := (hh.2.2.margin_iff y u b δ).mpr hd
  rw [← hh.1,← hh.2.1] at hm
  exact ⟨hh,hm.2.trans hg⟩

end Competition

end TetrominoDeposition.Cell
