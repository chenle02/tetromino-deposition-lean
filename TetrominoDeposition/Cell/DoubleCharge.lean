/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.FairCharge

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

lemma charges_total (hd : J.Nodup) (u : ℝ) (r T : Time) (p : ParentHistory) (x : TrialField) :
    ENNReal.ofReal (ordinaryCost u r T p J x) =
      trialCharge u r T p J true x + trialCharge u r T p J false x := by
  let F := slotEligible u r T p (keepMask x)
  have hcount : (J.toFinset.filter fun z => F z).card = (J.filter F).length := by
    rw [← List.toFinset_filter]
    exact List.toFinset_card_of_nodup (hd.filter _)
  change ENNReal.ofReal ((J.filter F).length : ℝ) = _
  rw [ENNReal.ofReal_natCast,← hcount]
  unfold trialCharge
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _z ∈ J.toFinset.filter (fun z => F z), (1:ℝ≥0∞) := by simp
    _ = _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      cases hx : keepMask x z <;> simp [F,slotCharge,hx]

lemma chronology.double_discarded (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (u : ℝ) (δ : unitInterval) :
    (∫⁻ x, ENNReal.ofReal (ordinaryCost u r T p J x) ∂fieldLaw δ) =
      2 * ∫⁻ x, trialCharge u r T p J false x ∂fieldLaw δ := by
  simp_rw [charges_total h.distinct]
  rw [lintegral_add_left (h.trial_meas hp u true),h.trial_eq hp u δ,two_mul]

end TetrominoDeposition.Cell
