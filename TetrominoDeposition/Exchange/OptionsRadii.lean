/-
Le Chen. The part without a model: Fubini and Markov. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsRadiiTarget
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Exchange

namespace RareRadii

open scoped Classical in
/-- If a fraction above ε/2 of the sets has mass above 1/10, then the event that more than
a fraction ε/40 of them occur has mass at least ε/40. -/
lemma fibre {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (D : Finset ℕ) (F : ℕ → Set Ω) {ε : ℝ} (hε : 0 < ε) (hF : ∀ j ∈ D, MeasurableSet (F j))
    {B : Set Ω} (hB : MeasurableSet B)
    (hBF : ∀ y, y ∉ B → ((D.filter fun j => y ∈ F j).card : ℝ) ≤ ε/40 * D.card)
    (h : ε/2 * (D.card : ℝ) < ((D.filter fun j => 1/10 < ν.real (F j)).card : ℝ)) :
    ε/40 ≤ ν.real B := by
  have hD : (0:ℝ) < D.card := by
    rcases D.eq_empty_or_nonempty with rfl | hn
    · simp at h
    · exact_mod_cast hn.card_pos
  have hint : ∀ j ∈ D, Integrable ((F j).indicator (1 : Ω → ℝ)) ν := fun j hj =>
    (integrable_const (1:ℝ)).indicator (hF j hj)
  have hintB : Integrable (B.indicator (1 : Ω → ℝ)) ν := (integrable_const (1:ℝ)).indicator hB
  have hcard : ∀ y, ∑ j ∈ D, (F j).indicator (1 : Ω → ℝ) y =
      ((D.filter fun j => y ∈ F j).card : ℝ) := fun y => by
    simp only [indicator_apply,Pi.one_apply,Finset.sum_boole]
  have h1 : ∑ j ∈ D, ν.real (F j) ≤ ε/40 * D.card + D.card * ν.real B := by
    calc ∑ j ∈ D, ν.real (F j) = ∑ j ∈ D, ∫ y, (F j).indicator (1 : Ω → ℝ) y ∂ν :=
          Finset.sum_congr rfl fun j hj => (integral_indicator_one (hF j hj)).symm
      _ = ∫ y, ∑ j ∈ D, (F j).indicator (1 : Ω → ℝ) y ∂ν := (integral_finsetSum _ hint).symm
      _ ≤ ∫ y, (ε/40 * D.card + D.card * B.indicator (1 : Ω → ℝ) y) ∂ν := by
          refine integral_mono (integrable_finsetSum _ hint)
            ((integrable_const _).add (hintB.const_mul _)) fun y => ?_
          change ∑ j ∈ D, (F j).indicator (1 : Ω → ℝ) y ≤ _
          rw [hcard]
          by_cases hy : y ∈ B
          · have : ((D.filter fun j => y ∈ F j).card : ℝ) ≤ D.card := by
              exact_mod_cast Finset.card_filter_le _ _
            simp only [indicator_of_mem hy,Pi.one_apply,mul_one]
            linarith [mul_pos hε hD]
          · simpa only [indicator_of_notMem hy,mul_zero,add_zero] using hBF y hy
      _ = _ := by
          rw [integral_add (integrable_const _) (hintB.const_mul _),integral_const_mul (D.card : ℝ),
            integral_indicator_one hB]
          simp
  have h2 : (1/10 : ℝ) * ((D.filter fun j => 1/10 < ν.real (F j)).card : ℝ) ≤
      ∑ j ∈ D, ν.real (F j) := by
    calc _ = ∑ j ∈ D.filter (fun j => 1/10 < ν.real (F j)), (1/10 : ℝ) := by
          rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ j ∈ D.filter (fun j => 1/10 < ν.real (F j)), ν.real (F j) :=
          Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => measureReal_nonneg
  have h3 : D.card * (ε/40) ≤ D.card * ν.real B := by linarith
  exact le_of_mul_le_mul_left h3 hD

end RareRadii

theorem rareRadiiSupply.{u,w} : RareRadiiSupply.{u,w} := by
  classical
  intro Ω Ω' _ _ μ ν _ _ D fail ε δ hε hm hδ
  let B : Set (Ω × Ω') := {w | ε/40 * (D.card : ℝ) < ((D.filter fun j => w ∈ fail j).card : ℝ)}
  have hB : MeasurableSet B := by
    have hs : Measurable fun w : Ω × Ω' => ∑ j ∈ D, (fail j).indicator (1 : Ω × Ω' → ℝ) w :=
      Finset.measurable_sum _ fun j hj => measurable_one.indicator (hm j hj)
    have e : B = {w | ε/40 * (D.card : ℝ) <
        ∑ j ∈ D, (fail j).indicator (1 : Ω × Ω' → ℝ) w} := by
      ext w
      simp only [B,mem_ofPred_eq,indicator_apply,Pi.one_apply,Finset.sum_boole]
    rw [e]
    exact measurableSet_lt measurable_const hs
  have hsub : {x | ε/2 * (D.card : ℝ) <
      ((D.filter fun j => 1/10 < ν.real {y | (x,y) ∈ fail j}).card : ℝ)} ⊆
        {x | ENNReal.ofReal (ε/40) ≤ ν (Prod.mk x ⁻¹' B)} := by
    intro x hx
    have h := RareRadii.fibre ν D (fun j => {y | (x,y) ∈ fail j}) hε
      (fun j hj => measurable_prodMk_left (hm j hj)) (measurable_prodMk_left (x := x) hB)
      (fun y hy => not_lt.mp hy) hx
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (ofReal_measureReal (measure_ne_top _ _))
  have hc : ENNReal.ofReal (ε/40) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  calc _ ≤ μ {x | ENNReal.ofReal (ε/40) ≤ ν (Prod.mk x ⁻¹' B)} := measure_mono hsub
    _ ≤ (∫⁻ x, ν (Prod.mk x ⁻¹' B) ∂μ) / ENNReal.ofReal (ε/40) :=
        meas_ge_le_lintegral_div (measurable_measure_prodMk_left hB).aemeasurable hc
          ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (40/ε) * (μ.prod ν) B := by
        rw [← Measure.prod_apply hB,ENNReal.div_eq_inv_mul,
          ← ENNReal.ofReal_inv_of_pos (by positivity),inv_div]
    _ ≤ _ := by gcongr

end TetrominoDeposition.Exchange
