/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Product

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open AnchorPanel

namespace Bands

variable {L R : Weights} {n : Counts} {p q : History}
  {a b c d v h g : ℝ} {I J : Set ℤ}

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditional form of Shells.Interior.weight_markov. The clocks are
on the actual sample space, the weights are fixed and the bad events
may be arbitrarily dependent. -/
lemma discard_of_total (hw : ∀ i, 0 ≤ wt L R i) {K δ : ℝ}
    (htotal : (∑ i, wt L R i) ≤ K*K) (hK : 0 < K) (hδ : 0 < δ)
    (E : Index L R → Set Ω) (hm : ∀ i, MeasurableSet (E i))
    (he : ∀ i, P.real (E i) ≤ δ/(2*K*K)) :
    ∃ F : Set Ω, MeasurableSet F ∧ P.real F ≤ δ ∧
      ∀ ω ∉ F, (∑ i, if ω ∈ E i then wt L R i else 0) < 1/2 := by
  let f := fun i => (E i).indicator (fun _ => wt L R i)
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (f i) P :=
    (integrable_const _).indicator (hm i)
  have hn : 0 ≤ᵐ[P] (fun ω => ∑ i, f i ω) :=
    Eventually.of_forall fun ω => Finset.sum_nonneg fun i _ =>
      indicator_nonneg (fun _ _ => hw i) _
  have hm' : Measurable (fun ω => ∑ i, f i ω) :=
    Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator (hm i))
  have hbound := mul_meas_ge_le_integral_of_nonneg hn (integrable_finsetSum _ hi) (1/2)
  have hs (i) : (∫ ω, f i ω ∂P) ≤ δ/(2*K*K) * wt L R i := by
    unfold f
    rw [integral_indicator (hm i),setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (he i) (hw i)
  rw [integral_finsetSum _ hi] at hbound
  have hub := hbound.trans (Finset.sum_le_sum fun i _ => hs i)
  rw [← Finset.mul_sum] at hub
  have hsmall := hub.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  have heq : δ/(2*K*K) * (K*K) = δ/2 := by field_simp
  rw [heq] at hsmall
  refine ⟨_,measurableSet_le (measurable_const (a := (1:ℝ)/2)) hm',by linarith only [hsmall],?_⟩
  intro ω hω
  have hlo : (∑ i, f i ω) < 1/2 := not_le.mp hω
  simpa only [f,Set.indicator] using hlo

end Bands

end TetrominoDeposition.Sh.AnchorCylinder
