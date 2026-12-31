/-
Le Chen. The sticky score at the output zero as a function of the record, on any space and on
the model space. Used by part B of unit F3.
-/
module

public import TetrominoDeposition.Mix.MedianTarget
public import TetrominoDeposition.Mix.SpeedModel
public import TetrominoDeposition.Cell.StripChoicesClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma unit_pos : 0 < X.d := Real.sqrt_pos.2 X.pos

lemma physical_cast {s : ℝ} (hs : 0 ≤ s) : (X.physical s : ℝ) = s / X.α :=
  Real.coe_toNNReal _ (div_nonneg hs X.pos.le)

lemma back_physical {s : ℝ} (hs : 0 ≤ s) : (X.α : ℝ) * X.physical s = s := by
  rw [physical_cast X hs, mul_div_cancel₀ _ X.pos.ne']

/-- Sticky ages and clock times correspond: every clock time is the image of α times it. -/
lemma physical_back (t : Time) : X.physical (X.α * t) = t := by
  apply NNReal.coe_injective
  rw [physical_cast X (mul_nonneg X.pos.le t.coe_nonneg), mul_div_cancel_left₀ _ X.pos.ne']

lemma physical_mul (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (j:Time) * X.physical s = X.physical (j * s) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, physical_cast X hs, physical_cast X (by positivity), NNReal.coe_natCast]
  ring

lemma zero_score {T : ℝ} (hT : 0 ≤ T) (u : ℝ) :
    zeroScore X T u ∘ reading X = X.score 0 T u 0 := by
  have hw : X.slab 0 T = initialWindow (X.physical T) := by
    apply Subtype.ext
    simp [Diagram.slab, moveWindow, initialWindow, Diagram.physical]
  funext ω
  have ha : (X.α : ℝ) ≠ 0 := X.pos.ne'
  simp only [Function.comp_apply, zeroScore, Units.record, reading, recordScore, Diagram.score,
    hw, physical_cast X hT]
  congr 1
  field_simp

lemma reading_film {X : Diagram Film} (hN : X.N = frames) (hB : X.B = flags) :
    reading X = tape := by
  funext f
  rw [reading, hN, hB]
  exact (tape_eq f).symm

end TetrominoDeposition.Mix
