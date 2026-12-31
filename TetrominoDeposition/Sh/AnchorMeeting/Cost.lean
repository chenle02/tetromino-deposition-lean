/-
Le Chen. T:sh-order. Marked misses and terminals without a recent ring. Book,
Chapters 13 and 20. The expectations are estimated by L1. Adapted from Cell.MeetingMass and
RecentLaunch.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Tests

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting.Box

open Graphical Cell Cell.Retention

open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time}
  {u a b : ℝ} {i : ℤ} {m : ℕ} {Λ : Finset ℤ} {O D A : ParentHistory}
  {E : ℤ → Set ParentHistory}

/-- Transport the cost of a marked miss to a single terminal at zero.
The finite box can only decrease the incoming mass. -/
lemma markedCost_mean (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (hrt : r ≤ T) (Λ : Finset ℤ) (he : ∀ i, MeasurableSet (E i))
    (hs : ∀ i, ∀ᵐ ω ∂P, parentRecord N B R ω ∈ E i ↔
      anchorHistory (shift i (N ω)) ∈ E 0) :
    (∫ ω, markedCost u r T Λ E (parentRecord N B R ω) ∂P) ≤
      P.real {ω | anchorHistory (N ω) ∈ E 0} := by
  let H := parentRecord N B R
  let U := (anchorHistory ⁻¹' E 0).indicator (fun _ => (1:ℝ≥0∞))
  have mu : Measurable U := measurable_const.indicator (history_meas (he 0))
  have mh := parentRecord_meas h hr
  have me : MeasurableSet {ω | anchorHistory (N ω) ∈ E 0} := h.1.1 (history_meas (he 0))
  have hi : (∫⁻ ω, received u r T U (N ω) ∂P) = P {ω | anchorHistory (N ω) ∈ E 0} := by
    rw [(transfer h.1 u hrt mu).2,← lintegral_indicator_one me]
    exact lintegral_congr fun ω => by simp [U,indicator]
  have hn : 0 ≤ᵐ[P] fun ω => markedCost u r T Λ E (H ω) :=
    Eventually.of_forall fun _ => (markedCost_bounds _ _ _ _ _ _).1
  rw [integral_eq_lintegral_of_nonneg_ae hn
    ((markedCost_meas u r T Λ he).comp mh).aestronglyMeasurable,measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine le_trans ?_ hi.le
  apply lintegral_mono_ae
  filter_upwards [(depth_and_good h.1).2,ae_all_iff.mpr hs] with ω hw ht
  have hx : readAncestor u r T (H ω) = anchorAncestor u r T (N ω) := origin_eq hw u r T
  unfold markedCost received
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (eventUnit_bounds _).1)]
  refine le_trans (Finset.sum_le_sum ?_) (sum_le_tsum Λ)
  intro i _
  rw [hx]
  have eq : H ω ∈ E i ↔ anchorHistory (shift i (N ω)) ∈ E 0 := ht i
  simp only [U,indicator,anchorDescendants,mem_ofPred_eq,mem_preimage,eventUnit,eq]
  by_cases ha : anchorAncestor u r T (N ω) i = 0
  · by_cases hb : anchorHistory (shift i (N ω)) ∈ E 0 <;> simp [ha,hb]
  simp [ha]

lemma offBand_cost (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (hrt : r ≤ T) (Λ : Finset ℤ) (a b : ℝ) :
    (∫ ω, markedCost u r T Λ (offBand u T a b) (parentRecord N B R ω) ∂P) ≤
      P.real {ω | height u (N ω) T 0 ∉ Icc a (a+b)} := by
  simpa only [offBand_zero,lineValue,anchorHistory] using markedCost_mean h hr u hrt Λ
    (offBand_meas u T a b) (offBand_shift h.1 B R u T a b)

lemma noRecent_cost (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (hrt : r ≤ T) (Λ : Finset ℤ) :
    (∫ ω, markedCost u r T Λ (noRecent r T) (parentRecord N B R ω) ∂P) ≤
      Real.exp (-((T:ℝ)-(r:ℝ))/2) := by
  refine (markedCost_mean h hr u hrt Λ (noRecent_meas r T) ?_).trans_eq (quiet_half h R hrt)
  intro i
  exact Eventually.of_forall fun ω => by simp [noRecent,anchorHistory,shift,parentRecord]

lemma recent_duration (ho : good O.1.1) (hrt : r ≤ T)
    (hl : O ∉ noRecent r T i) (u : ℝ) :
    ((T:ℝ)-(r:ℝ))/2 ≤ (lastVisit (anchorHistory O.1.1) r T (readVisits u r T i O) : ℝ) - (r:ℝ) := by
  have hh : O.1.1 i (halfCut r T) < O.1.1 i T :=
    lt_of_not_ge fun he => hl (Nat.sub_eq_zero_of_le he)
  have hv := before_arrival ho.1 hh le_rfl
  have ht := arrival_horizon O.1.1 i T (O.1.1 i (halfCut r T))
  have hx := (arrival_spec ho.1 hh).1
  have hw := visit_word ho u r T i
  have he : halfCut r T < lastVisit (anchorHistory O.1.1) r T (readVisits u r T i O) := by
    cases h : readVisits u r T i O with
    | nil =>
      rw [h] at hw
      exact (hw _ ⟨(halfCut_bounds hrt).1.trans_lt hv,ht⟩ hx).elim
    | cons z l =>
      rw [h] at hw
      obtain ⟨v,hs,hr,ha,rfl,_⟩ := hw
      exact (hv.trans_le (ha _ ⟨(halfCut_bounds hrt).1.trans_lt hv,ht⟩ hx)).trans_eq
        (arrival_of_ring ho.1 hr hs.2).2.symm
  have h := NNReal.coe_lt_coe.mpr he
  rw [halfCut_value] at h
  linarith

end TetrominoDeposition.Sh.Meeting.Box
