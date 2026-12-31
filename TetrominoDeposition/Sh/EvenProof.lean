/-
T:sh-order. Evenness of the supported square and edge-first bar speeds. Book, Chapters 4 and
20. The clock and score arguments adapt Cell/SpatialLaw.lean, ScoreFieldLaw.lean and
EvenVelocity.lean to a fixed Dirac mark.
-/
module

public import TetrominoDeposition.Sh.EvenProofRoute
import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Filter

namespace TetrominoDeposition.Sh
open Graphical Cell

namespace Reflection

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {g : Mark} {d : ℤ}

/-- With a single width the anchor reflection permutes whole clock records. -/
lemma clock_law (d : ℤ) (h : Clocks P N) :
    Clocks P (turn d ∘ N) ∧ IdentDistrib (turn d ∘ N) N P P := by
  have inj : Injective (anchor d) := (show Involutive (anchor d) from twice d).injective
  have hi := h.2.2.1.precomp inj
  constructor
  · exact ⟨Measurable.of_eval fun _ => h.1.eval,
      h.2.1.mono (fun _ hω i => hω (anchor d i)), hi,
      fun i => h.2.2.2.1 (anchor d i), fun i => h.2.2.2.2 (anchor d i)⟩
  · exact independent_family hi h.2.2.1 (fun _ => h.1.eval)
      (fun _ => h.1.eval) fun i => site_law h h (anchor d i) i

/-- All coordinates of a Dirac field agree with the fixed mark on one event. -/
lemma constant_marks (h : Inputs (Measure.dirac g) P N B) :
    ∀ᵐ ω ∂P, B ω = fun _ => g := by
  have all : ∀ᵐ ω ∂P, ∀ i, B ω i = g :=
    ae_all_iff.mpr fun i => hasLaw_dirac_iff.mp (h.2.2.2.2 i)
  exact all.mono fun _ hω => funext hω

/-- Apply the measurable score reader to both clock records. Its agreement
with the route supremum is used separately on the two search events. -/
lemma opposite (hg : Symmetric g d) (h : Inputs (Measure.dirac g) P N B)
    (x : ℝ) (t : Time) :
    IdentDistrib (scoreFromZero N B .output (-x) 0 t)
      (scoreFromZero N B .output x 0 t) P P := by
  obtain ⟨hr, hd⟩ := clock_law d h.1
  let read := fun n : Counts => (readScores (n, fun _ => g) 0 (initialWindow t) .output x).1
  have eval : Measurable (fun v : ScoreField => (v 0 (initialWindow t) .output x).1) :=
    measurable_id.eval.eval.eval.eval.fst
  have hm : Measurable read := eval.comp (scores_meas.comp (measurable_id.prodMk measurable_const))
  have agree (n : Counts) (hn : good n ∧ exactDepth n) :
      read n = lineScore n (fun _ => g) 0 (initialWindow t) .output x := by
    unfold read
    rw [scores_eq hn.1 hn.2]
    rfl
  have law := hd.comp hm
  refine (IdentDistrib.of_ae_eq law.aemeasurable_fst ?_).symm.trans
    (law.trans (IdentDistrib.of_ae_eq law.aemeasurable_snd ?_))
  · filter_upwards [constant_marks h, search_event hr] with ω hb hn
    simp only [comp_apply, scoreFromZero, hb]
    exact (agree _ hn).trans (score_eq hg _ _ _)
  · filter_upwards [constant_marks h, search_event h.1] with ω hb hn
    simp only [comp_apply, scoreFromZero, hb]
    exact agree _ hn

lemma even.{u} (hg : Symmetric g d) : DiracSpeedEven.{u} g := by
  intro Ω _ P _ N B h x
  unfold velocity lineSpeed
  simp only [fun t => (opposite hg h x t).integral_eq]

end Reflection

/-- Physical-speed symmetry for the two Dirac laws of T:sh-order. -/
theorem evenSpeed.{u} : EvenSpeed.{u} :=
  ⟨Reflection.even Reflection.square, Reflection.even Reflection.bar⟩

end TetrominoDeposition.Sh
