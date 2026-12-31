/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.MeetingMass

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

lemma halfCut_value (r T : Time) : (halfCut r T : ℝ) = ((r:ℝ)+(T:ℝ))/2 := by
  simp [halfCut]

lemma halfCut_bounds (hrt : r ≤ T) : halfCut r T ∈ Icc r T := by
  have hv := NNReal.coe_le_coe.mpr hrt
  constructor <;> apply NNReal.coe_le_coe.mp <;> rw [halfCut_value] <;> linarith

omit [IsProbabilityMeasure P] in
lemma quiet_half (h : MarkedClocks α P N B) (R : Ω → Bits) (hrt : r ≤ T) :
    P.real {ω | parentRecord N B R ω ∈ noRecent r T 0} =
      Real.exp (-((T:ℝ)-(r:ℝ))/2) := by
  let f := fun ω => N ω 0 T - N ω 0 (halfCut r T)
  have hm : Measurable f := h.1.1.eval.eval.sub h.1.1.eval.eval
  have hf := h.1.2.2.2.2 0 _ _ (halfCut_bounds hrt).2
  change (P (f ⁻¹' {0})).toReal = _
  rw [← Measure.map_apply hm (measurableSet_singleton _),← measureReal_def,
    show P.map f = _ from hf.map_eq,poissonMeasure_real_singleton,
    NNReal.coe_sub (halfCut_bounds hrt).2,halfCut_value]
  simp
  ring

lemma noRecent_cost (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (hrt : r ≤ T) (Λ : Finset ℤ) :
    (∫ ω, markedCost u r T Λ (noRecent r T) (parentRecord N B R ω) ∂P) ≤
      Real.exp (-((T:ℝ)-(r:ℝ))/2) := by
  refine (markedCost_mean h hr u r T Λ (noRecent_meas r T) ?_).trans_eq (quiet_half h R hrt)
  intro i
  exact Eventually.of_forall fun ω => by
    simp [noRecent,moveHistory,translate,shift,parentRecord]

lemma recent_duration (ho : good O.1.1) (hrt : r ≤ T)
    (hl : O ∉ noRecent r T i) (u : ℝ) :
    ((T:ℝ)-(r:ℝ))/2 ≤ (lastVisit O r T (readVisits u r T i O) : ℝ) - (r:ℝ) := by
  have hh : O.1.1 i (halfCut r T) < O.1.1 i T :=
    lt_of_not_ge fun he => hl (Nat.sub_eq_zero_of_le he)
  have hv := before_arrival ho.1 hh le_rfl
  have ht := arrival_horizon O.1.1 i T (O.1.1 i (halfCut r T))
  have hx := (arrival_spec ho.1 hh).1
  have hw := visit_word ho u r T i
  have he : halfCut r T < lastVisit O r T (readVisits u r T i O) := by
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

end TetrominoDeposition.Cell
