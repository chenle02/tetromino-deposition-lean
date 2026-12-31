/-
Le Chen. The three exceptional estimates depend only on the law of the change. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Cell.StripReplacementTarget
public import TetrominoDeposition.Cell.LiftRamp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripReplacement

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} {F : Ω → ℝ} {G : Ω' → ℝ}
  {M R π C S : ℝ}

lemma same_integral (h : IdentDistrib F G P Q) {B : Set ℝ} (hb : MeasurableSet B)
    {φ : ℝ → ℝ} (hm : Measurable φ) :
    (∫ p in F ⁻¹' B, φ (F p) ∂P) = ∫ q in G ⁻¹' B, φ (G q) ∂Q := by
  rw [← setIntegral_map hb hm.aestronglyMeasurable h.aemeasurable_fst,
    ← setIntegral_map hb hm.aestronglyMeasurable h.aemeasurable_snd, h.map_eq]

lemma same_excess (h : IdentDistrib F G P Q) (hx : excessMoments Q G M R π C S) :
    excessMoments P F M R π C S := by
  have hb : MeasurableSet {z : ℝ | M < |z|} :=
    measurableSet_lt measurable_const (by fun_prop)
  refine ⟨?_,?_,?_⟩
  · exact (congrArg ENNReal.toReal (h.measure_mem_eq hb)).le.trans hx.1
  · exact (same_integral h hb (φ := fun z => z^2) (measurable_id.pow_const 2)).le.trans hx.2.1
  exact (same_integral h hb (φ := fun z => |z|) (by fun_prop)).le.trans hx.2.2

end StripReplacement

end TetrominoDeposition.Cell
