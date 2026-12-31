/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.WeightBound
public import TetrominoDeposition.Cell.DeepIntegral

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

lemma weight_integral (h : Inputs μ P N B) (side : EndFixed) (v : ℝ)
    (hδ : 0 < δ) (hθ : 0 < θ) (ht : 8*(1+θ*(1+|u|)) ≤ (T : ℝ))
    (hb : 0 < ⌊δ*T⌋₊) (hw : δ*T/2 ≤ (⌊δ*T⌋₊ : ℝ)) (hbT : ⌊δ*T⌋₊ ≤ T) :
    let W := blockWeight N B side u θ ⌊δ*T⌋₊ T
    Integrable W P ∧ (∫ ω, W ω ∂P) ≤ baseCost δ θ v +
      P.real (highWindow N B side u v δ T) * highCost δ θ u + deepBudget δ T := by
  let b := ⌊δ*T⌋₊
  let E := aboveBlock N B side u v b T
  let X := blockWeight N B side u θ b T
  have he : NullMeasurableSet E P :=
    nullMeasurableSet_lt aemeasurable_const (blockScore_meas h side u b T)
  have hi : Integrable (E.indicator fun _ => highCost δ θ u) P :=
    (integrable_const _).indicator₀ he
  obtain ⟨hd,hd'⟩ := deep_integral h.1 side hδ hb hbT
  have hc : Integrable (fun _ : Ω => baseCost δ θ v) P := integrable_const _
  have hi' := (hc.add hi).add hd
  have hm := block_majorant h side v hδ hθ ht hb hw
  have hx : Integrable X P := by
    refine hi'.mono' (weight_meas h side u θ b T).aestronglyMeasurable ?_
    filter_upwards [hm] with ω hw'
    rw [Real.norm_of_nonneg hw'.1]
    exact hw'.2
  refine ⟨hx, (integral_mono_ae hx hi' (hm.mono fun _ h => h.2)).trans ?_⟩
  rw [integral_add' (hc.add hi) hd,integral_add' hc hi,integral_const,probReal_univ,
    one_smul,integral_indicator₀ he,setIntegral_const,smul_eq_mul]
  exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right
    (measureReal_mono (above_subset hb)) (baseCost_pos hδ θ _).le) _) hd'

end TetrominoDeposition.Cell
