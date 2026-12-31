/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.PositiveSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t T : Time}

lemma expected_bdd (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) :
    BddAbove (range (expectedRatio P N B side u)) := by
  refine ⟨96 * Real.exp 1 * (1+|u|),?_⟩
  rintro _ ⟨m,rfl⟩
  exact (expected_bound h side u m).2

lemma ratio_le_speed (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (m : ℕ) :
    expectedRatio P N B side u m ≤ lineSpeed P N B side u :=
  le_csSup (expected_bdd h side u) (mem_range_self m)

lemma speed_bounds (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) :
    1 ≤ lineSpeed P N B side u ∧
      lineSpeed P N B side u ≤ 96 * Real.exp 1 * (1+|u|) := by
  refine ⟨(expected_bound h side u 0).1.trans (ratio_le_speed h side u 0),?_⟩
  apply csSup_le (range_nonempty (expectedRatio P N B side u))
  rintro _ ⟨m,rfl⟩
  exact (expected_bound h side u m).2

omit [IsProbabilityMeasure P] in
lemma speed_witness {a : ℝ} (ha : a < lineSpeed P N B side u) :
    ∃ T : Time, 0 < T ∧ a * (T : ℝ) < ∫ ω, scoreFromZero N B side u 0 T ω ∂P := by
  by_contra! he
  refine ha.not_ge (csSup_le (range_nonempty (expectedRatio P N B side u)) ?_)
  rintro _ ⟨m,rfl⟩
  refine (div_le_iff₀ (show (0 : ℝ) < ((m+1 : ℕ) : ℝ) by positivity)).mpr ?_
  simpa only [NNReal.coe_natCast] using he (m+1 : ℕ) (by positivity)

end TetrominoDeposition.Cell
