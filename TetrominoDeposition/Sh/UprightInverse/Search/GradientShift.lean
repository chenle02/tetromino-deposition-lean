/-
Le Chen. T:sh-order, I9c. Translation invariance of the flat upright field. Book, Chapter
20. Adapted from SQ1 Q11 Duration/GradientShift.lean for the upright bar.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.Flat
public import TetrominoDeposition.Sh.AnchorLawsProof
public import Mathlib.Probability.IdentDistrib

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- Read the entire flat profile from a single translated anchor field, so
the two endpoints of any increment shift together. -/
lemma flat_profile_identDistrib (hN : Clocks P N) (t : Time) (d : ℤ) :
    IdentDistrib (fun ω j => field N t 0 (j+d) ω) (fun ω j => field N t 0 j ω) P P := by
  have h := (Anchor.anchorLaws (3/4) (by constructor <;> norm_num) Ω P N hN).1 d
  have hm : Measurable (fun (X : AnchorField) (j : ℤ) =>
      (X j (Cell.initialWindow t)).2 .output 0) :=
    Measurable.of_eval fun j =>
      (measurable_pi_apply (0 : ℝ)).comp ((measurable_pi_apply Cell.EndFixed.output).comp
        (measurable_snd.comp ((measurable_pi_apply (Cell.initialWindow t)).comp
          (measurable_pi_apply j))))
  exact h.comp hm

lemma flat_identDistrib (hN : Clocks P N) (t : Time) (d j : ℤ) :
    IdentDistrib (field N t 0 (j+d)) (field N t 0 j) P P := by
  exact (flat_profile_identDistrib hN t d).comp (measurable_pi_apply j)

end TetrominoDeposition.Sh.Upright.Inverse.Search
