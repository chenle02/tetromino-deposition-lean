/-
Le Chen. Marked descendants on the line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.PriorityExtend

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

def parentRecord (N : Ω → Counts) (B R : Ω → Bits) (ω : Ω) : ParentHistory := ((N ω,B ω),R ω)

omit [IsProbabilityMeasure P] in
lemma parentRecord_meas (h : MarkedClocks α P N B) (hr : Priorities β P N B R) :
    Measurable (parentRecord N B R) := (h.1.1.prodMk h.2.1).prodMk hr.1

lemma priority_law {M : S → Counts} {D A : S → Bits}
    (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (g : MarkedClocks α Q M D) (ha : Priorities β Q M D A) :
    IdentDistrib (parentRecord N B R) (parentRecord M D A) P Q := by
  have hb : IdentDistrib R A P Q :=
    independent_family hr.2.2.1 ha.2.2.1 (fun _ => hr.1.eval) (fun _ => ha.1.eval)
      (fun i => (hr.2.2.2 i).map_eq.trans (ha.2.2.2 i).map_eq.symm)
  refine ⟨(parentRecord_meas h hr).aemeasurable,(parentRecord_meas g ha).aemeasurable,?_⟩
  unfold parentRecord
  rw [hr.2.1.map_prod_eq_prod_map_map (h.1.1.prodMk h.2.1).aemeasurable hr.1.aemeasurable,
    ha.2.1.map_prod_eq_prod_map_map (g.1.1.prodMk g.2.1).aemeasurable ha.1.aemeasurable,
    (input_law h g).map_eq,hb.map_eq]

lemma priority_zero (hr : Priorities β P N B R) (hz : β = 0) :
    ∀ᵐ ω ∂P, ∀ i, R ω i = false := by
  subst β
  refine ae_all_iff.mpr fun i => hasLaw_dirac_iff.mp ?_
  simpa only [bernoulliMeasure_zero] using hr.2.2.2 i

end TetrominoDeposition.Cell
