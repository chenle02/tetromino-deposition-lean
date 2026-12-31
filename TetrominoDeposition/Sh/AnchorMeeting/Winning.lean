/-
Le Chen. T:sh-order. Counting the paths with enough repeats. Book, Chapters 13 and
20. Adapted from Cell.WinningEdge, WinningInput and WinningTerm. This event is measured before
applying the stopping rule.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Fit
public import TetrominoDeposition.Sh.AnchorMeeting.Cost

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

/-- Count successful paths independently of whether the density
later stops. The cost of stopping will be added separately. -/
def winningEdge (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) : Set RepeatInput :=
  {p | p.1.1 ∈ fitting u r T m Λ i ∧ p.1.1 ∉ noRecent r T i ∧
    b < (repeatValue u r T i p : ℝ)}

def winningTotal (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (p : RepeatInput) : ℝ :=
  min (m:ℝ) (∑ i ∈ Λ, eventUnit (p ∈ winningEdge u r T b m Λ i))

lemma winningEdge_meas (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) :
    MeasurableSet (winningEdge u r T b m Λ i) :=
  ((fitting_meas u r T m Λ i).preimage measurable_fst.fst).inter
    (((noRecent_meas r T i).compl.preimage measurable_fst.fst).inter
      (measurableSet_lt measurable_const
        ((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp (repeatValue_meas u r T i))))

lemma winningTotal_meas (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) :
    Measurable (winningTotal u r T b m Λ) :=
  measurable_const.min (Finset.measurable_fun_sum _ fun _ _ =>
    eventUnit_meas (winningEdge_meas _ _ _ _ _ _ _))

lemma winningTotal_int {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {f : S → RepeatInput} (hf : Measurable f) (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ)
    (Λ : Finset ℤ) :
    Integrable (fun z => winningTotal u r T b m Λ (f z)) Q := by
  refine Integrable.of_bound ((winningTotal_meas _ _ _ _ _ _).comp hf).aestronglyMeasurable m ?_
  filter_upwards with z
  have he : 0 ≤ winningTotal u r T b m Λ (f z) :=
    le_min (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => (eventUnit_bounds _).1)
  rw [Real.norm_eq_abs,abs_of_nonneg he]
  exact min_le_left _ _

lemma winningTotal_eq {p : RepeatInput} (hf : fitTotal u r T m Λ p.1.1 ≤ (m:ℝ)) (b : ℝ) :
    winningTotal u r T b m Λ p = ∑ i ∈ Λ, eventUnit (p ∈ winningEdge u r T b m Λ i) := by
  refine min_eq_right (le_trans (Finset.sum_le_sum ?_) hf)
  intro i _
  by_cases h : p ∈ winningEdge u r T b m Λ i
  · simp [eventUnit,h,h.1]
  rw [show eventUnit (p ∈ winningEdge u r T b m Λ i) = 0 from ite_eq_right h]
  exact (eventUnit_bounds _).1

def winTerm (H : Ω → ParentHistory) (O : ParentHistory)
    (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) (z : Ω × Bits) :=
  eventUnit (repeatAgainst H O z ∈ winningEdge u r T b m Λ i)

lemma winTerm_set {H : Ω → ParentHistory} (mh : Measurable H) (O : ParentHistory)
    (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) :
    MeasurableSet {z | repeatAgainst H O z ∈ winningEdge u r T b m Λ i} :=
  (winningEdge_meas u r T b m Λ i).preimage (repeatAgainst_meas mh O)

lemma winTerm_int {H : Ω → ParentHistory} (mh : Measurable H) (O : ParentHistory)
    (δ : unitInterval) (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) :
    Integrable (winTerm H O u r T b m Λ i) (P.prod (coinLaw δ)) :=
  eventUnit_int (winTerm_set mh O u r T b m Λ i)

lemma winTerm_bound (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (hrt : r ≤ T)
    (hb : 0 ≤ b) (hs : 32*(1+b) ≤ (δ:ℝ) * ((T:ℝ)-r))
    (ho : good O.1.1)
    (hi : O ∈ fitting u r T m Λ i) (hl : O ∉ noRecent r T i) :
    3/4 ≤ ∫ z, winTerm (parentRecord N B R) O u r T b m Λ i z ∂P.prod (coinLaw δ) := by
  let H := parentRecord N B R
  let Q := P.prod (coinLaw δ)
  let W := {z | repeatAgainst H O z ∈ winningEdge u r T b m Λ i}
  have mw : MeasurableSet W := winTerm_set (parentRecord_meas h hr) O _ _ _ _ _ _ _
  have ht := anchorRepeatTail δ Ω P N h.1 r T hrt u O.1.1 ho i _
    (visit_word ho u r T i) (recent_duration ho hrt hl u) b hb hs
  have hw : Q.real Wᶜ ≤ 1/4 := by
    refine le_trans (real_event_le ?_) ht
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good h.1).2] with z hz
    intro he
    refine le_of_not_gt fun hgt => he ⟨hi,hl,?_⟩
    change b < (repeatValue u r T i ((O,H z.1),z.2) : ℝ)
    rw [repeatValue_eq (D:=H z.1) hz]
    exact hgt
  rw [measureReal_compl mw,probReal_univ] at hw
  change 3/4 ≤ ∫ z, eventUnit (z ∈ W) ∂Q
  rw [eventUnit_mean (q:=fun z => z ∈ W) mw]
  change 3/4 ≤ Q.real W
  linarith

lemma winTerm_lower (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (hrt : r ≤ T)
    (hb : 0 ≤ b) (hs : 32*(1+b) ≤ (δ:ℝ) * ((T:ℝ)-r))
    (ho : good O.1.1)
    (u : ℝ) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) :
    3/4 * eventUnit (O ∈ fitting u r T m Λ i) ≤
      eventUnit (readAncestor u r T O i = 0 ∧ O ∈ noRecent r T i) +
      ∫ z, winTerm (parentRecord N B R) O u r T b m Λ i z ∂P.prod (coinLaw δ) := by
  have he : 0 ≤ ∫ z, winTerm (parentRecord N B R) O u r T b m Λ i z ∂P.prod (coinLaw δ) :=
    integral_nonneg fun _ => (eventUnit_bounds _).1
  have hu := (eventUnit_bounds (readAncestor u r T O i = 0 ∧ O ∈ noRecent r T i)).1
  by_cases hi : O ∈ fitting u r T m Λ i
  · rw [show eventUnit (O ∈ fitting u r T m Λ i) = 1 from ite_eq_left hi,mul_one]
    by_cases hl : O ∈ noRecent r T i
    · rw [show eventUnit (readAncestor u r T O i = 0 ∧ O ∈ noRecent r T i) = 1 from
        ite_eq_left ⟨hi.1,hl⟩]
      linarith
    exact (winTerm_bound h hr hrt hb hs ho hi hl).trans (le_add_of_nonneg_left hu)
  rw [show eventUnit (O ∈ fitting u r T m Λ i) = 0 from ite_eq_right hi,mul_zero]
  exact add_nonneg hu he

end TetrominoDeposition.Sh.Meeting.Box
