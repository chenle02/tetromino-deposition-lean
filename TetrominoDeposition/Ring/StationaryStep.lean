/-
Le Chen. An independent head and tail and the one-step transition. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Relative
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]

instance streamProbability (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (streamLaw L μ) := by
  unfold streamLaw
  infer_instance

lemma stream_iid (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] :
    IID (streamLaw L μ) (letterLaw L μ) id :=
  ⟨measurable_id,iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id),
    fun i => (eval_preserving (letterLaw L μ) i).hasLaw⟩

lemma IID.stream {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Stream L} (h : IID P (letterLaw L μ) Z) : HasLaw Z (streamLaw L μ) P :=
  h.2.1.hasLaw_infinitePi h.2.2 h.1.aemeasurable

lemma later_preserving (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (later n) (streamLaw L μ) (streamLaw L μ) :=
  let h := (stream_iid L μ).later n
  h.stream.measurePreserving h.1

lemma head_indep (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] :
    IndepFun (fun z : Stream L => z 0) (later 1) (streamLaw L μ) :=
  ((stream_iid L μ).strip 1).comp (measurable_pi_apply 0) measurable_id

lemma split_preserving (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : Stream L => (z 0,later 1 z)) (streamLaw L μ)
      ((letterLaw L μ).prod (streamLaw L μ)) :=
  ((head_indep L μ).hasLaw_prod ((stream_iid L μ).2.2 0) (later_preserving L μ 1).hasLaw)
    |>.measurePreserving ((measurable_pi_apply 0).prodMk (later_preserving L μ 1).measurable)

def relativeStep (p : Surface L × Letter L) := relative (launch p.1 p.2)

lemma relativeStep_meas : Measurable (relativeStep (L := L)) :=
  measurable_from_prod_countable_left fun a => relative_meas.comp (launch_meas a)

omit [NeZero L] in
lemma evolve_one (p : Surface L × Stream L) : evolve 1 p = relativeStep (p.1,p.2 0) := rfl

lemma count_one (μ : Measure Mark) [IsProbabilityMeasure μ]
    (π : Measure (Surface L)) [IsProbabilityMeasure π] :
    countTransition μ 1 π = (π.prod (letterLaw L μ)).map relativeStep := by
  have hm := (MeasurePreserving.id π).prod (eval_preserving (letterLaw L μ) (0:ℕ))
  rw [← hm.map_eq,Measure.map_map relativeStep_meas hm.measurable]
  rfl

end TetrominoDeposition.Ring
