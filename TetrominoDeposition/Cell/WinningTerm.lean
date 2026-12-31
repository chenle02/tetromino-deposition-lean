/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.WinningInput

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time}
  {u a b : ℝ} {i y : ℤ} {m : ℕ} {Λ : Finset ℤ} {O D A : ParentHistory}
  {E : ℤ → Set ParentHistory}

lemma winTerm_bound (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (ha : 0 < α) (hβ : β = 0 ∨ (β:ℝ) = 1/2) (hrt : r ≤ T)
    (hb : 0 ≤ b) (hs : 16*(1+b) ≤ (δ:ℝ) * matchRate α * ((T:ℝ)-r))
    (ho : good O.1.1) (hm : allowedMarks α β O)
    (hi : O ∈ fitting u r T m Λ i) (hl : O ∉ noRecent r T i) :
    3/4 ≤ ∫ z, winTerm (parentRecord N B R) O u r T b m Λ i z ∂P.prod (coinLaw δ) := by
  let H := parentRecord N B R
  let Q := P.prod (coinLaw δ)
  let W := {z | repeatAgainst H O z ∈ winningEdge u r T b m Λ i}
  have mw : MeasurableSet W := winTerm_set (parentRecord_meas h hr) O _ _ _ _ _ _ _
  have ht := repeatTail α β δ ha hβ Ω P N B R h hr r T hrt u O ho hm i _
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
    (ha : 0 < α) (hβ : β = 0 ∨ (β:ℝ) = 1/2) (hrt : r ≤ T)
    (hb : 0 ≤ b) (hs : 16*(1+b) ≤ (δ:ℝ) * matchRate α * ((T:ℝ)-r))
    (ho : good O.1.1) (hm : allowedMarks α β O)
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
    exact (winTerm_bound h hr ha hβ hrt hb hs ho hm hi hl).trans (le_add_of_nonneg_left hu)
  rw [show eventUnit (O ∈ fitting u r T m Λ i) = 0 from ite_eq_right hi,mul_zero]
  exact add_nonneg hu he

end TetrominoDeposition.Cell
