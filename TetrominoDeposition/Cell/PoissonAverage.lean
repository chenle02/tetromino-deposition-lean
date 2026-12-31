/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.OutwardLaw
public import TetrominoDeposition.Cell.SizeBias

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

open scoped ENNReal

omit [IsProbabilityMeasure P] in
lemma poisson_average {X : Ω → ℕ} {r : Time} (h : HasLaw X (poissonMeasure r) P) :
    Integrable (fun ω => (X ω:ℝ)) P ∧ (∫ ω, (X ω:ℝ) ∂P) = r := by
  have hm := ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
    h.aemeasurable).aestronglyMeasurable
  have e := size_shift r (fun _ => 1)
  simp only [mul_one,lintegral_const,measure_univ] at e
  have f := lintegral_map' (measurable_of_countable
    (Nat.cast : ℕ → ℝ≥0∞)).aemeasurable h.aemeasurable
  rw [h.map_eq,e] at f
  refine ⟨⟨hm,?_⟩,?_⟩
  · rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs,Nat.abs_cast,ENNReal.ofReal_natCast,← f]
    exact ENNReal.coe_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => Nat.cast_nonneg _) hm]
    simp only [ENNReal.ofReal_natCast,← f,ENNReal.coe_toReal]

lemma outward_average (h : MarkedClocks α P N B) (hst : s ≤ t) (y : ℤ) (right : Bool) :
    let R := fun ω => outward right (N ω) (B ω) s t y
    Integrable (fun ω => (R ω:ℝ)) P ∧ (∫ ω, (R ω:ℝ) ∂P) = (α:ℝ)*((t:ℝ)-s) := by
  have he := poisson_average (outward_law h hst y right)
  rw [NNReal.coe_mul,NNReal.coe_sub hst] at he
  exact he

end TetrominoDeposition.Cell
