/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.ClockCost
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J : List Slot} {z : Slot} {i : ℤ} {Λ : Finset ℤ}
  {x : TrialField} {α β δ : unitInterval}

lemma bounded_test {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {A : S → ParentHistory} (ha : AEMeasurable A Q)
    {m : ℝ} {F : ParentHistory → ℝ} (mf : Measurable F)
    (hf : ∀ p, 0 ≤ F p ∧ F p ≤ m) :
    Integrable (F ∘ A) Q := by
  refine Integrable.of_bound (mf.comp_aemeasurable ha).aestronglyMeasurable m ?_
  filter_upwards with z
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hf _).1]
  exact (hf _).2

lemma stop_integrable {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {A : S → ParentHistory} {J : S → List Slot} {X : S → TrialField}
    (hm : AEMeasurable (fun z => boxStop δ u r T (A z) (J z) (X z)) Q) :
    Integrable (fun z => boxStop δ u r T (A z) (J z) (X z)) Q := by
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards with z
  unfold boxStop
  split <;> simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits}

lemma compare_fibres {Y Z : Ω × TrialField → ℝ} {c : ℝ}
    (hy : Integrable Y (P.prod (fieldLaw δ))) (hz : Integrable Z (P.prod (fieldLaw δ)))
    (he : ∀ᵐ ω ∂P, (∫ x, Y (ω,x) ∂fieldLaw δ) ≤ c * (∫ x, Z (ω,x) ∂fieldLaw δ)) :
    (∫ z, Y z ∂P.prod (fieldLaw δ)) ≤ c * (∫ z, Z z ∂P.prod (fieldLaw δ)) := by
  rw [integral_prod _ hy,integral_prod _ hz,← integral_const_mul]
  exact integral_mono_ae hy.integral_prod_left (hz.integral_prod_left.const_mul c) he

lemma price_of_stop {S C : Ω × TrialField → ℝ} {k : ℝ}
    (hs : Integrable S (P.prod (fieldLaw δ))) (hc : Integrable C (P.prod (fieldLaw δ)))
    (hcost : (∫ z, C z ∂P.prod (fieldLaw δ)) ≤ 6*k)
    (he : ∀ᵐ ω ∂P, (∫ x, S (ω,x) ∂fieldLaw δ) ≤
      16*(δ:ℝ)^2 * (∫ x, C (ω,x) ∂fieldLaw δ)) :
    (∫ z, S z ∂P.prod (fieldLaw δ)) ≤ 96*(δ:ℝ)^2*k := by
  refine (compare_fibres hs hc he).trans ?_
  calc
    _ ≤ 16*(δ:ℝ)^2 * (6*k) := mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = _ := by ring

end TetrominoDeposition.Cell
