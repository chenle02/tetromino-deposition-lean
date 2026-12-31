/-
Le Chen. Joint law of the ordinary marked clocks and the proposals. For the fixed-fraction
meeting argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.ProposalTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {S T U V : Type*} [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSpace U] [MeasurableSpace V]
  {P : Measure S} {Q : Measure T} {M : Measure U}

lemma mp_of_first {f : S → T} {g : T → U} (h : MeasurePreserving f P Q)
    (mg : Measurable g) (hh : MeasurePreserving (g ∘ f) P M) :
    MeasurePreserving g Q M := by
  refine ⟨mg,?_⟩
  rw [← h.map_eq,Measure.map_map mg h.measurable,hh.map_eq]

lemma mp_back {f : S → T} {g : T → S} (h : MeasurePreserving f P Q) (mg : Measurable g)
    (hi : LeftInverse g f) : MeasurePreserving g Q P :=
  mp_of_first h mg (by rw [hi.comp_eq_id]; exact MeasurePreserving.id P)

lemma left_assoc (A : Measure S) (B : Measure T) (C : Measure U)
    [SFinite B] [SFinite C] :
    MeasurePreserving (fun p : S × T × U => ((p.1,p.2.1),p.2.2))
      (A.prod (B.prod C)) ((A.prod B).prod C) :=
  mp_back (measurePreserving_prodAssoc A B C)
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd) fun _ => rfl

lemma swap_tail (A : Measure S) (B : Measure T) (C : Measure U)
    [SFinite A] [SFinite B] [SFinite C] :
    MeasurePreserving (fun p : S × T × U => (p.2.1,p.1,p.2.2))
      (A.prod (B.prod C)) (B.prod (A.prod C)) :=
  (measurePreserving_prodAssoc B A C).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id C)).comp (left_assoc A B C))

lemma pair_by_side (A : Measure S) (B : Measure T) (C : Measure U) (D : Measure V)
    [SFinite A] [SFinite B] [SFinite C] [SFinite D] :
    MeasurePreserving (fun p : (S × T) × U × V => ((p.1.1,p.2.1),p.1.2,p.2.2))
      ((A.prod B).prod (C.prod D)) ((A.prod C).prod (B.prod D)) :=
  (left_assoc A C (B.prod D)).comp
    (((MeasurePreserving.id A).prod (swap_tail B C D)).comp
      (measurePreserving_prodAssoc A B (C.prod D)))

end TetrominoDeposition.Cell
