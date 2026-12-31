/-
Le Chen. The part without a model. From few failures over all clocks to few
radii at which the failure is likely under the fresh clocks alone. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsFreshTarget
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Exchange

open scoped Classical in
/-- One fixed a: many likely failures give many failures at once. -/
lemma fresh_fraction {B : Type*} [MeasurableSpace B] {ν : Measure B} [IsProbabilityMeasure ν]
    {R : Finset ℕ} {F : ℕ → Set B} (hF : ∀ j, MeasurableSet (F j)) {p η : ℝ} (hp : 0 < p)
    (hη : 0 < η) (h : η * (R.card : ℝ) < ((R.filter fun j => p < ν.real (F j)).card : ℝ)) :
    p*η/2 ≤ ν.real {b | p*η/2 * (R.card : ℝ) < ((R.filter fun j => b ∈ F j).card : ℝ)} := by
  have hm : (0:ℝ) < R.card :=
    ((mul_nonneg hη.le (Nat.cast_nonneg _)).trans_lt h).trans_le
      (Nat.cast_le.mpr (Finset.card_filter_le _ _))
  have hc (b : B) : ((R.filter fun j => b ∈ F j).card : ℝ) =
      ∑ j ∈ R, (F j).indicator (fun _ => (1:ℝ)) b := by
    simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      indicator_apply]
  have hi (j) : Integrable ((F j).indicator fun _ => (1:ℝ)) ν :=
    (integrable_const _).indicator (hF j)
  let S := {b | p*η/2 * (R.card : ℝ) < ((R.filter fun j => b ∈ F j).card : ℝ)}
  have hS : MeasurableSet S := by
    unfold S
    simp only [hc]
    exact measurableSet_lt measurable_const
      (Finset.measurable_fun_sum R fun j _ => measurable_const.indicator (hF j))
  -- the mean number of failures
  have h1 : p * (η * (R.card : ℝ)) < ∫ b, ∑ j ∈ R, (F j).indicator (fun _ => (1:ℝ)) b ∂ν := by
    rw [integral_finsetSum _ fun j _ => hi j]
    refine (mul_lt_mul_of_pos_left h hp).trans_le ?_
    calc p * ((R.filter fun j => p < ν.real (F j)).card : ℝ)
        = ∑ _j ∈ R.filter fun j => p < ν.real (F j), p := by
          rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ j ∈ R.filter fun j => p < ν.real (F j), ν.real (F j) :=
          Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
      _ ≤ ∑ j ∈ R, ν.real (F j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => measureReal_nonneg
      _ = _ := Finset.sum_congr rfl fun j _ => by
          rw [integral_indicator_const _ (hF j),smul_eq_mul,mul_one]
  have h2 : ∫ b, ∑ j ∈ R, (F j).indicator (fun _ => (1:ℝ)) b ∂ν ≤
      p*η/2 * (R.card : ℝ) + ν.real S * (R.card : ℝ) := by
    have e : ∫ b, (p*η/2 * (R.card : ℝ) + S.indicator (fun _ => (R.card : ℝ)) b) ∂ν =
        p*η/2 * (R.card : ℝ) + ν.real S * (R.card : ℝ) := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hS),integral_const,
        integral_indicator_const _ hS]
      simp only [probReal_univ,smul_eq_mul,one_mul]
    rw [← e]
    refine integral_mono (integrable_finsetSum R fun j _ => hi j)
      ((integrable_const _).add ((integrable_const _).indicator hS)) fun b => ?_
    change ∑ j ∈ R, (F j).indicator (fun _ => (1:ℝ)) b ≤ _
    rw [← hc]
    by_cases hb : b ∈ S
    · rw [indicator_of_mem hb]
      exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [indicator_of_notMem hb,add_zero]
      exact not_lt.mp hb
  refine le_of_mul_le_mul_right ?_ hm
  linarith

/-- X08, M2: integrate over the original clocks. -/
theorem freshCountSupply : FreshCountSupply := by
  classical
  intro A B _ _ θ ν _ _ R E hE p η hp hη
  let S := {z : A × B | p*η/2 * (R.card : ℝ) < ((R.filter fun j => z ∈ E j).card : ℝ)}
  have hS : MeasurableSet S := by
    unfold S
    simp only [Finset.card_filter]
    exact measurableSet_lt measurable_const
      ((measurable_of_countable (f := fun k : ℕ => (k:ℝ))).comp
      (Finset.measurable_fun_sum R fun j _ => Measurable.ite (hE j) measurable_const
        measurable_const))
  have hc : 0 < p*η/2 := by positivity
  have hm := measurable_measure_prodMk_left (ν := ν) hS
  have e : (θ.prod ν).real S = ∫ a, ν.real (Prod.mk a ⁻¹' S) ∂θ := by
    simp only [measureReal_def]
    rw [Measure.prod_apply hS,integral_toReal hm.aemeasurable
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]
  have hi : Integrable (fun a => ν.real (Prod.mk a ⁻¹' S)) θ :=
    Integrable.of_bound hm.ennreal_toReal.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
    fun _ => measureReal_nonneg) hi (p*η/2)
  rw [← e] at hk
  have hs : {a | η * (R.card : ℝ) <
      ((R.filter fun j => p < ν.real {b | (a,b) ∈ E j}).card : ℝ)} ⊆
      {a | p*η/2 ≤ ν.real (Prod.mk a ⁻¹' S)} := fun a ha =>
    fresh_fraction (fun j => measurable_prodMk_left (hE j)) hp hη ha
  refine (measureReal_mono hs).trans ?_
  rw [show 2/(p*η) = (p*η/2)⁻¹ by rw [inv_div],inv_mul_eq_div,le_div_iff₀ hc,mul_comm]
  exact hk

end TetrominoDeposition.Exchange
