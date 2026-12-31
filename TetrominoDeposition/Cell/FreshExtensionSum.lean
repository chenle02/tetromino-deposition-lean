/-
Le Chen. The gain comparison on a fresh extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FreshExtensionTarget
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace FreshExtension

open scoped ENNReal

def weight (i : ℤ) := 1/(1+|(i:ℝ)|)^2

lemma weights : Summable weight := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply Summable.of_nat_of_neg
  · simpa [weight,add_comm] using h
  · simpa [weight,add_comm] using h

lemma sum_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G : ℤ → Ω → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hi : ∀ i, Integrable (G i) P) (hp : ∀ i ω, 0 ≤ G i ω)
    (hc : ∀ i, (∫ x, G i x ∂P) ≤ weight i*b) :
    ∃ V : Ω → ℝ, Integrable V P ∧
      (∫ x, V x ∂P) ≤ (∑' i, weight i)*b ∧
      ∀ᵐ x ∂P, 0 ≤ V x ∧ ∀ i, G i x ≤ V x := by
  let W := fun x => ∑' i, ENNReal.ofReal (G i x)
  have hm : AEMeasurable W P :=
    AEMeasurable.tsum fun i => (hi i).aemeasurable.ennreal_ofReal
  have hh : (∫⁻ x, W x ∂P) ≤ ENNReal.ofReal ((∑' i, weight i)*b) := by
    unfold W
    rw [lintegral_tsum (fun i => (hi i).aemeasurable.ennreal_ofReal),
      ← tsum_mul_right,ENNReal.ofReal_tsum_of_nonneg
        (fun i => by unfold weight; positivity) (weights.mul_right b)]
    refine tsum_le_tsum fun i => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hp i))]
    exact ENNReal.ofReal_le_ofReal (hc i)
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
  have ht := ae_lt_top' hm hf
  refine ⟨fun x => (W x).toReal,integrable_toReal_of_lintegral_ne_top hm hf,?_,?_⟩
  · rw [integral_toReal hm ht]
    exact ENNReal.toReal_le_of_le_ofReal (by
      exact mul_nonneg (tsum_nonneg fun i => by unfold weight; positivity) hb) hh
  filter_upwards [ht] with x hx
  refine ⟨ENNReal.toReal_nonneg,fun i => ?_⟩
  rw [← ENNReal.toReal_ofReal (hp i x)]
  exact ENNReal.toReal_mono hx.ne (le_tsum (f:=fun j => ENNReal.ofReal (G j x)) i)

end FreshExtension

end TetrominoDeposition.Cell
