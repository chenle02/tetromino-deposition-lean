/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.ReadChanged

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

lemma selectBox_meas {E : Type*} [MeasurableSpace E]
    (Λ : Finset ℤ) (r T : Time) {f : List Slot → InputTrial → E}
    (hf : ∀ J, Measurable (f J)) :
    Measurable fun a : InputTrial => f (readBox Λ r T a.1.1.1) a := by
  let : MeasurableSpace (List Slot) := ⊤
  let : MeasurableSingletonClass (List Slot) := ⟨fun _ => trivial⟩
  have hm : Measurable (readBox Λ r T) := measurable_to_countable' (readBox_meas Λ r T)
  have hg : Measurable fun a : List Slot × InputTrial => f a.1 a.2 :=
    measurable_from_prod_countable_right hf
  exact hg.comp ((hm.comp measurable_fst.fst.fst).prodMk measurable_id)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits}

lemma clock_readers (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (Λ : Finset ℤ) (δ : unitInterval) (u : ℝ) (r T : Time) :
    let H := parentRecord N B R
    let Q := P.prod (fieldLaw δ)
    let J := fun ω => readBox Λ r T (N ω)
    AEMeasurable (fun z : Ω × TrialField => ordinaryCost u r T (H z.1) (J z.1) z.2) Q ∧
    AEMeasurable (fun z : Ω × TrialField => boxStop δ u r T (H z.1) (J z.1) z.2) Q ∧
    AEMeasurable (fun z : Ω × TrialField => accelerated δ u r T (H z.1) (J z.1) z.2) Q := by
  intro H Q J
  let f (z : Ω × TrialField) : InputTrial := (H z.1,z.2)
  have mf : Measurable f :=
    ((parentRecord_meas h hr).comp measurable_fst).prodMk measurable_snd
  have he : ∀ᵐ z ∂Q, good (H z.1).1.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good h.1).2] with z hz
    exact hz
  have hc (ω) (hp : good (H ω).1.1) : chronology Λ r T (H ω).1.1 (J ω) :=
    (readBox_spec hp Λ r T _).mpr rfl
  refine ⟨((selectBox_meas Λ r T (readCost_meas u r T)).comp mf).aemeasurable.congr ?_,
    ((selectBox_meas Λ r T (readStop_meas δ u r T)).comp mf).aemeasurable.congr ?_,?_⟩
  · filter_upwards [he] with z hz
    exact readCost_eq (hc z.1 hz) hz u z.2
  · filter_upwards [he] with z hz
    exact congrArg (fun b : State => if 2 ≤ b.density then (1:ℝ) else 0)
      (readDecision_eq (hc z.1 hz) hz δ u z.2)
  · have hm := (masked_meas true).comp (measurable_fst.prodMk
      (selectBox_meas Λ r T (readChanged_meas δ u r T)))
    apply (hm.comp mf).aemeasurable.congr
    filter_upwards [he] with z hz
    exact congrArg (fun b : State => maskedHistory (H z.1)
      (writeMask (J z.1) (exteriorMask (J z.1) (keepMask z.2)) b.past.reverse) true)
      (readDecision_eq (hc z.1 hz) hz δ u z.2)

end TetrominoDeposition.Cell
