/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.FlipKeep
public import TetrominoDeposition.Cell.ReadDecision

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

def slotCharge (u : ℝ) (r T : Time) (p : ParentHistory) (z : Slot)
    (e : Bool) (x : TrialField) : ℝ≥0∞ :=
  if slotEligible u r T p (keepMask x) z = true ∧ keepMask x z = e then 1 else 0

lemma chronology.charge_meas (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (hz : z ∈ J) (u : ℝ) (e : Bool) : Measurable (slotCharge u r T p z e) := by
  have hm : Measurable fun x => slotEligible u r T p (keepMask x) z := by
    simp_rw [← h.read_eligible hp hz]
    exact test_pair_meas (F:=fun p k => readEligible u r T p k z)
      (readEligible_meas u r T z) measurable_const keep_meas
  exact Measurable.ite ((measurableSet_eq_fun hm measurable_const).inter
    (measurableSet_eq_fun keep_meas.eval measurable_const)) measurable_const measurable_const

lemma chronology.charge_eq (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (hz : z ∈ J) (u : ℝ) (δ : unitInterval) :
    (∫⁻ x, slotCharge u r T p z true x ∂fieldLaw δ) =
      ∫⁻ x, slotCharge u r T p z false x ∂fieldLaw δ := by
  rw [← (flipKeep_law δ z).lintegral_comp (h.charge_meas hp hz u true)]
  apply lintegral_congr
  intro x
  simp only [slotCharge,h.flip_test hp hz]
  cases hx : (x z).1 <;> simp [keepMask,flipKeep,hx]

def trialCharge (u : ℝ) (r T : Time) (p : ParentHistory) (J : List Slot)
    (e : Bool) (x : TrialField) :=
  ∑ z ∈ J.toFinset, slotCharge u r T p z e x

lemma chronology.trial_meas (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (u : ℝ) (e : Bool) : Measurable (trialCharge u r T p J e) :=
  Finset.measurable_fun_sum _ fun _ hz => h.charge_meas hp (List.mem_toFinset.mp hz) u e

lemma chronology.trial_eq (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (u : ℝ) (δ : unitInterval) :
    (∫⁻ x, trialCharge u r T p J true x ∂fieldLaw δ) =
      ∫⁻ x, trialCharge u r T p J false x ∂fieldLaw δ := by
  have hm (e : Bool) (z) (hz : z ∈ J.toFinset) :=
    h.charge_meas hp (List.mem_toFinset.mp hz) u e
  unfold trialCharge
  rw [lintegral_finsetSum _ (hm true),lintegral_finsetSum _ (hm false)]
  exact Finset.sum_congr rfl fun z hz => h.charge_eq hp (List.mem_toFinset.mp hz) u δ

end TetrominoDeposition.Cell
