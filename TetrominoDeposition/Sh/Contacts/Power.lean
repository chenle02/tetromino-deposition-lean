/-
Le Chen. T:sh-order. The pathwise identity before taking expectations. Book,
Chapter 20 (E:sh-contacts-10).
-/
module

public import TetrominoDeposition.Sh.Contacts.Time
public import TetrominoDeposition.Sh.Contacts.Cumulative

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

namespace Cumulative

variable {t : Time} {E : ℤ → Set ℝ}

/-- One copy of physical time per price, restricted to the accepted cuts. -/
def mass (t : Time) (E : ℤ → Set ℝ) : Measure ℝ :=
  Measure.sum fun a => (volume.restrict (Ioc (0 : ℝ) (t : ℝ))).restrict (E a)

lemma mass_univ (hm : ∀ a, NullMeasurableSet (E a) (volume.restrict (Ioc 0 (t : ℝ)))) :
    mass t E univ =
      ∑' a, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), (E a).indicator (fun _ => (1 : ℝ≥0∞)) r := by
  rw [mass, Measure.sum_apply _ MeasurableSet.univ]
  refine tsum_congr fun a => ?_
  rw [lintegral_indicator₀ (hm a), setLIntegral_const, one_mul, Measure.restrict_apply_univ]

lemma mass_tail (hm : ∀ a, NullMeasurableSet (E a) (volume.restrict (Ioc 0 (t : ℝ))))
    {s : ℝ} (hs : 0 ≤ s) :
    mass t E (Ioi s) =
      ∑' a, ∫⁻ r in Ioc s (t : ℝ), (E a).indicator (fun _ => (1 : ℝ≥0∞)) r := by
  rw [mass, Measure.sum_apply _ measurableSet_Ioi]
  refine tsum_congr fun a => ?_
  have he : (volume.restrict (Ioc 0 (t : ℝ))).restrict (Ioi s) =
      volume.restrict (Ioc s (t : ℝ)) := by
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi, max_eq_right hs]
  rw [← he, lintegral_indicator₀ ((hm a).mono Measure.restrict_le_self),
    setLIntegral_const, one_mul, Measure.restrict_apply measurableSet_Ioi,
    Measure.restrict_apply₀ ((hm a).mono Measure.restrict_le_self), inter_comm]

lemma mass_power (hm : ∀ a, NullMeasurableSet (E a) (volume.restrict (Ioc 0 (t : ℝ)))) (k : ℕ) :
    mass t E univ ^ (k + 1) = (↑(k + 1) : ℝ≥0∞) *
      ∑' a, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ),
        (E a).indicator (fun u => mass t E (Ioi u) ^ k) r := by
  let : SFinite (mass t E) := by unfold mass; infer_instance
  let : NullSingletonClass (mass t E) := by
    refine ⟨fun x => ?_⟩
    rw [mass, Measure.sum_apply _ (measurableSet_singleton x)]
    simp
  rw [power]
  congr 1
  rw [mass, lintegral_sum_measure]
  refine tsum_congr fun a => ?_
  rw [lintegral_indicator₀ (hm a)]

end Cumulative

/-- The power of J is the sum of the indicators times the k-th power
of earlier J, multiplied by k+1. Only the given record is used. -/
lemma contactTime_power {n : Counts} {t : Time} {A B : Sources} {h : ℝ}
    (hm : ∀ a, NullMeasurableSet {r : ℝ | Contact n t r.toNNReal A B a h}
      (volume.restrict (Ioc 0 (t : ℝ)))) (k : ℕ) :
    contactTime n t A B h ^ (k + 1) = (↑(k + 1) : ℝ≥0∞) *
      ∑' a, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ),
        {u : ℝ | Contact n t u.toNNReal A B a h}.indicator
          (fun u => earlier n t u.toNNReal A B h ^ k) r := by
  let E := fun a => {u : ℝ | Contact n t u.toNNReal A B a h}
  have hmass : Cumulative.mass t E univ = contactTime n t A B h :=
    Cumulative.mass_univ hm
  rw [← hmass, Cumulative.mass_power hm]
  congr 1
  refine tsum_congr fun a => setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  have he : Cumulative.mass t E (Ioi r) = earlier n t r.toNNReal A B h := by
    unfold earlier atPrice
    rw [Real.coe_toNNReal r hr.1.le]
    exact Cumulative.mass_tail hm hr.1.le
  change (E a).indicator _ r = (E a).indicator _ r
  by_cases ha : r ∈ E a
  · rw [indicator_of_mem ha, indicator_of_mem ha, he]
  · rw [indicator_of_notMem ha, indicator_of_notMem ha]

end TetrominoDeposition.Sh.Contacts
