module

public import TetrominoDeposition.Cell.SizeBias

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- Preserve an arbitrary independent record while biasing the count. -/
lemma size_other {E : Type*} [MeasurableSpace E] {Z : Ω → ℕ} {Y : Ω → E}
    {r : Time} (mz : Measurable Z) (my : Measurable Y) (hz : HasLaw Z (poissonMeasure r) P)
    (hi : IndepFun Z Y P) {f : ℕ × E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, (Z ω : ℝ≥0∞) * f (Z ω, Y ω) ∂P) =
      (r : ℝ≥0∞) * ∫⁻ ω, f (Z ω + 1, Y ω) ∂P := by
  let F (x : ℕ × E) := (x.1 : ℝ≥0∞) * f x
  let G (x : ℕ × E) := f (x.1+1,x.2)
  have mF : Measurable F := by unfold F; fun_prop
  have mG : Measurable G := by unfold G; fun_prop
  have he := hi.map_prod_eq_prod_map_map mz.aemeasurable my.aemeasurable
  rw [hz.map_eq] at he
  change (∫⁻ ω, F (Z ω,Y ω) ∂P) = (r : ℝ≥0∞) * ∫⁻ ω, G (Z ω,Y ω) ∂P
  rw [← lintegral_map mF (mz.prodMk my), ← lintegral_map mG (mz.prodMk my), he,
    lintegral_prod_symm F mF.aemeasurable, lintegral_prod_symm G mG.aemeasurable,
    ← lintegral_const_mul _ mG.lintegral_prod_left]
  exact lintegral_congr fun y => size_shift r (fun n => f (n,y))

end TetrominoDeposition.Cell
