/-
Le Chen. Marked descendants on the line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.PriorityLaw
public import TetrominoDeposition.Cell.ParentReadClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {B R : Ω → Bits} {α β : unitInterval} {r t : Time}
  {p : ParentHistory} {y : ℤ}

def readAncestor (u : ℝ) (r t : Time) (p : ParentHistory) (y : ℤ) : ℤ :=
  let C := readChoices 0 t true (p.1.1,p.1.2,initialLine u,p.2)
  y + (readOffsets t true (p.1.1,C,r,t,y)).sum

lemma readAncestor_meas (u : ℝ) (r t : Time) : Measurable (readAncestor u r t) := by
  let : MeasurableSpace (List ℤ) := ⊤
  let : MeasurableSingletonClass (List ℤ) := ⟨fun _ => trivial⟩
  have hm : Measurable (readOffsets t true) :=
    measurable_to_countable' (readOffsets_fiber t true)
  have hc : Measurable fun p : ParentHistory =>
      readChoices 0 t true (p.1.1,p.1.2,initialLine u,p.2) :=
    (readChoices_meas 0 t true).comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk (measurable_const.prodMk measurable_snd)))
  apply Measurable.of_eval
  intro y
  exact measurable_const.add ((measurable_of_countable (fun l : List ℤ => l.sum)).comp
    (hm.comp (measurable_fst.fst.prodMk (hc.prodMk measurable_const))))

lemma readAncestor_eq (hp : good p.1.1) (u : ℝ) (r t : Time) :
    readAncestor u r t p = ancestor u r t p := by
  funext y
  simp only [readAncestor,readChoices_eq hp,
    readOffsets_eq true hp (parents_legal p.1.1 p.1.2 0 t (initialLine u) true p.2) (le_refl t)]
  rfl

lemma ancestor_meas (h : MarkedClocks α P N B) (hr : Priorities β P N B R) (u : ℝ) (r t : Time) :
    AEMeasurable (ancestor u r t ∘ parentRecord N B R) P := by
  refine ((readAncestor_meas u r t).comp (parentRecord_meas h hr)).aemeasurable.congr ?_
  filter_upwards [(depth_and_good h.1).2] with ω hw
  exact readAncestor_eq (p:=parentRecord N B R ω) hw u r t

end TetrominoDeposition.Cell
