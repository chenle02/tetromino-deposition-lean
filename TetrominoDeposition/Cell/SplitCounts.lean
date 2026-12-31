/-
Le Chen. The deterministic cut in the line model. Book, Chapters 2 and 4.
-/
module

public import TetrominoDeposition.Cell.SplitCopies
public import TetrominoDeposition.Cell.Uncoloured
public import TetrominoDeposition.Ordered.Rearrange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

/-- After separating the two mark arrays, split the counts and
pair each copy of the counts with the corresponding mark array. -/
def assembleCut (a : Time) (z : Ordered.Joint Counts Marks) : Catalogue × Catalogue :=
  (stopped z.1.1 z.2.1 a,(z.1.2,z.2.2))

lemma assemble_meas (a : Time) : Measurable (assembleCut a) :=
  ((measurable_stopped a).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)

lemma replace_counts (h : Inputs μ P N B) (a : Time) (R : Measure Marks)
    [IsProbabilityMeasure R] :
    let Q := P.map N
    (Q.prod (R.prod R)).map (copyMarks a) =
      ((Q.prod R).prod (Q.prod R)).map (Prod.map (atCut a) id) := by
  let Q := P.map N
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff h.1.1.aemeasurable).mpr inferInstance
  obtain ⟨hi,hd⟩ := uncolour_law h a
  have h₁ := separate_rest h.1.1 (spent_meas a) (elapsed_meas a) hi hd
  have h₂ := congrArg (fun ν : Measure (Counts × Counts) =>
    (ν.prod ((R.prod R).map id)).map (assembleCut a)) h₁
  have mr : Measurable (id : Marks × Marks → Marks × Marks) := measurable_id
  have m₁ := (spent_meas a).prodMk (elapsed_meas a)
  have m₂ := (spent_meas a).prodMap (measurable_id (α := Counts))
  rw [Measure.map_prod_map _ _ m₁ mr,Measure.map_prod_map _ _ m₂ mr,
    Measure.map_map (assemble_meas a) (m₁.prodMap mr),
    Measure.map_map (assemble_meas a) (m₂.prodMap mr)] at h₂
  have p := Ordered.pair_law Q R
  have e {A : Type} (u : A → Counts) (f : A → Counts × Counts)
      (h : ∀ n, (f n).1 = spent a (u n)) :
      assembleCut a ∘ Prod.map f (id : Marks × Marks → Marks × Marks) =
        fun z => (stopped (u z.1) z.2.1 a,((f z.1).2,z.2.2)) := by
    funext z
    simp [comp_apply,assembleCut,h,stopped,spent]
  rw [e id _ (fun _ => rfl),e Prod.fst _ (fun _ => rfl)] at h₂
  refine h₂.trans ?_
  exact (Measure.map_map ((atCut_meas a).prodMap measurable_id) p.measurable).symm.trans
    (congrArg (Measure.map (Prod.map (atCut a) id)) p.map_eq)

end TetrominoDeposition.Cell
