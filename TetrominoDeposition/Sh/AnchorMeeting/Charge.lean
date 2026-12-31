/-
Le Chen. T:sh-order. From all trials to discarded trials. Book, Chapters 13 and 20. Adapted from
Cell.FlipKeep, FairCharge, DoubleCharge, ChargedArrival and BillBound. The flip changes no decision
at the same ring.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Neighbour

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting.Box

open Graphical Cell Cell.Retention

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J : List Slot} {z : Slot} {i : ℤ} {Λ : Finset ℤ}
  {x : TrialField} {α β δ : unitInterval}

lemma Schedule.flip_test (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (hz : z ∈ J) (u : ℝ) (x : TrialField) :
    slotEligible u r T p (keepMask (flipKeep z x)) z =
      slotEligible u r T p (keepMask x) z :=
  pretest_mask hp (h.flip_before hp hz x) (h.time hp hz).2.1.1 u r z.1

def slotCharge (u : ℝ) (r T : Time) (p : ParentHistory) (z : Slot)
    (e : Bool) (x : TrialField) : ℝ≥0∞ :=
  if slotEligible u r T p (keepMask x) z = true ∧ keepMask x z = e then 1 else 0

lemma Schedule.charge_meas (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (hz : z ∈ J) (u : ℝ) (e : Bool) : Measurable (slotCharge u r T p z e) := by
  have hm : Measurable fun x => slotEligible u r T p (keepMask x) z := by
    simp_rw [← h.read_eligible hp hz]
    exact test_pair_meas (F:=fun p k => readEligible u r T p k z)
      (readEligible_meas u r T z) measurable_const keep_meas
  exact Measurable.ite ((measurableSet_eq_fun hm measurable_const).inter
    (measurableSet_eq_fun keep_meas.eval measurable_const)) measurable_const measurable_const

/-- The current fair bit is independent of the strict past. Flipping
it exchanges retained and discarded charges at this slot. -/
lemma Schedule.charge_eq (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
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

lemma Schedule.trial_meas (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (u : ℝ) (e : Bool) : Measurable (trialCharge u r T p J e) :=
  Finset.measurable_fun_sum _ fun _ hz => h.charge_meas hp (List.mem_toFinset.mp hz) u e

lemma Schedule.trial_eq (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (u : ℝ) (δ : unitInterval) :
    (∫⁻ x, trialCharge u r T p J true x ∂fieldLaw δ) =
      ∫⁻ x, trialCharge u r T p J false x ∂fieldLaw δ := by
  have hm (e : Bool) (z) (hz : z ∈ J.toFinset) :=
    h.charge_meas hp (List.mem_toFinset.mp hz) u e
  unfold trialCharge
  rw [lintegral_finsetSum _ (hm true),lintegral_finsetSum _ (hm false)]
  exact Finset.sum_congr rfl fun z hz => h.charge_eq hp (List.mem_toFinset.mp hz) u δ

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

lemma Schedule.double_discarded (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (u : ℝ) (δ : unitInterval) :
    (∫⁻ x, ENNReal.ofReal (ordinaryCost u r T p J x) ∂fieldLaw δ) =
      2 * ∫⁻ x, trialCharge u r T p J false x ∂fieldLaw δ := by
  simp_rw [charges_total h.distinct]
  rw [lintegral_add_left (h.trial_meas hp u true),h.trial_eq hp u δ,two_mul]

lemma Schedule.entry_ge (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (hz : z ∈ J) (hk : K z = false) (hc : slotEligible u r T p K z = true) :
    1 ≤ entryBill u r T (maskedHistory p K true,maskedHistory p K false)
      (discardIndex T p.1.1 K z) := by
  let m := portion false p.1.1 K
  let q := discardIndex T p.1.1 K z
  let O := maskedHistory p K true
  obtain ⟨hm,ht⟩ := h.discard_time hp hz hk
  change 1 ≤ if q.2 ∈ Finset.Ico (m z.1 r) (m z.1 T) then
    nearLabels u r T O (stamp m T q) z.1 else 0
  rw [ite_eq_left hm,ht]
  exact eligible_label (masked_good (p:=p) hp K true) (h.time hp hz).1.2 hc

lemma Schedule.charge_le (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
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

lemma Schedule.mean_le (h : Schedule Λ r T p.1.1 J) (hp : good p.1.1)
    (u : ℝ) (δ : unitInterval) :
    (∫⁻ x, ENNReal.ofReal (ordinaryCost u r T p J x) ∂fieldLaw δ) ≤
      2 * ∫⁻ x, fullBill u r T (proposalData p x).1 ∂fieldLaw δ := by
  rw [h.double_discarded hp]
  gcongr with x
  exact h.charge_le hp u x

end TetrominoDeposition.Sh.Meeting.Box
