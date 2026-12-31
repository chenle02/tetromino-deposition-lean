/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.FixedPathReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D : ParentHistory} {n : Counts} {z : Slot} {l : List Slot}
  {r T v : Time} {i : ℤ} {w : Set Time} {u : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

def proposalSample (N : Ω → Counts) (p : Ω × ThreeMarks) :=
  (withMarks (N p.1) p.2,p.2.2)

lemma proposal_sample (h : MarkedClocks α P N B) (β δ : unitInterval) :
    MeasurePreserving (proposalSample N) (P.prod (threeLaw α β δ))
      ((historyLaw (P.map N) α β).prod (coinLaw δ)) := by
  have hm : MeasurePreserving N P (P.map N) := ⟨h.1.1,rfl⟩
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff h.1.1.aemeasurable).mpr inferInstance
  let M := (coinLaw α).prod (coinLaw β)
  exact (((left_assoc (P.map N) (coinLaw α) (coinLaw β)).prod
    (MeasurePreserving.id (coinLaw δ))).comp (left_assoc (P.map N) M (coinLaw δ))).comp
    (hm.prod (MeasurePreserving.id (threeLaw α β δ)))

lemma repeats_input (h : MarkedClocks α P N B) (hr : Priorities β P N B R) (δ : unitInterval) :
    MeasurePreserving (fun p => (parentRecord N B R p.1,p.2)) (P.prod (coinLaw δ))
      ((historyLaw (P.map N) α β).prod (coinLaw δ)) := by
  have hh : MeasurePreserving (parentRecord N B R) P (historyLaw (P.map N) α β) :=
    ⟨parentRecord_meas h hr,parent_map h hr⟩
  exact hh.prod (MeasurePreserving.id (coinLaw δ))

def repeatSample (N : Ω → Counts) (B R : Ω → Bits) (O : ParentHistory) (r T : Time)
    (l : List Slot) (p : Ω × Bits) := gapLaplace O r T l (parentRecord N B R p.1,p.2)

lemma repeatSample_int (h : MarkedClocks α P N B) (hr : Priorities β P N B R) (δ : unitInterval)
    (O : ParentHistory) (r T : Time) (l : List Slot) :
    Integrable (repeatSample N B R O r T l) (P.prod (coinLaw δ)) := by
  have h₁ := repeats_input h hr δ
  have : IsFiniteMeasure ((historyLaw (P.map N) α β).prod (coinLaw δ)) := by
    rw [← h₁.map_eq]; infer_instance
  exact h₁.hasLaw.integrable_comp (gapLaplace_int _ O r T l)

end TetrominoDeposition.Cell
