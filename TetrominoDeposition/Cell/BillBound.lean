/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.ChargedArrival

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

lemma chronology.charge_le (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (u : ℝ) (x : TrialField) :
    trialCharge u r T p J false x ≤ fullBill u r T (proposalData p x).1 := by
  let K := keepMask x
  let F := J.toFinset.filter fun z => slotEligible u r T p K z = true ∧ K z = false
  let f := discardIndex T p.1.1 K
  let g := entryBill u r T (proposalData p x).1
  have hf (z) (hz : z ∈ F) := Finset.mem_filter.mp hz
  have hi : InjOn f (F : Set Slot) := h.discard_inj hp fun z hz =>
    ⟨List.mem_toFinset.mp (hf z hz).1,(hf z hz).2.2⟩
  calc
    _ = ∑ _z ∈ F, (1:ℝ≥0∞) := by unfold F; rw [Finset.sum_filter]; rfl
    _ ≤ ∑ z ∈ F, g (f z) := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨ha,hb,hc⟩ := hf z hz
      exact h.entry_ge hp (List.mem_toFinset.mp ha) hc hb
    _ = ∑ y ∈ F.image f, g y := (Finset.sum_image hi).symm
    _ ≤ ∑' y, g y := sum_le_tsum _

lemma chronology.mean_le (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (u : ℝ) (δ : unitInterval) :
    (∫⁻ x, ENNReal.ofReal (ordinaryCost u r T p J x) ∂fieldLaw δ) ≤
      2 * ∫⁻ x, fullBill u r T (proposalData p x).1 ∂fieldLaw δ := by
  rw [h.double_discarded hp]
  gcongr with x
  exact h.charge_le hp u x

end TetrominoDeposition.Cell
