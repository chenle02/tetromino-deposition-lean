/-
T:sh-order, P:sh-chord (Chapter 20), K3. K3c. The incoming score and physical speed, Chapter 4.
-/
module

public import TetrominoDeposition.Sh.Mirror.Target
public import TetrominoDeposition.Sh.Mirror.Routes
public import TetrominoDeposition.Sh.Mirror.Read
import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Mirror

open Graphical Cell Landing

/-- One measurable observable of the split counts on either space. -/
def read (y : ℤ) (v : Window) (u : ℝ) (c : Split) :=
  (readScores (total c, tape c) y v .output u).1

lemma read_meas (y : ℤ) (v : Window) (u : ℝ) : Measurable (read y v u) := by
  have he : Measurable (fun f : ScoreField => (f y v .output u).1) :=
    measurable_id.eval.eval.eval.eval.fst
  exact he.comp (scores_meas.comp (total_meas.prodMk tape_meas))

lemma read_eq {c : Split} (hn : good (total c) ∧ exactDepth (total c))
    (y : ℤ) (v : Window) (u : ℝ) :
    read y v u c = lineScore (total c) (tape c) y v .output u := by
  rw [read, scores_eq hn.1 hn.2]
  rfl

lemma original {n : Counts} {b : Marks} (hn : good n ∧ exactDepth n)
    (y : ℤ) (v : Window) (u : ℝ) :
    read y v u (count n b) = lineScore n b y v .output u := by
  have e : good (total (count n b)) ∧ exactDepth (total (count n b)) := by
    rw [total_count]
    exact hn
  have hs : Same (total (count n b)) (tape (count n b)) n b := fun _ _ _ =>
    (tape_fires (count_paths hn.1.1 b) e.1.1).trans (count_jump hn.1.1)
  exact (read_eq e y v u).trans (hs.score y v u)

universe w

lemma reflected (hc : ClockReflection.{w}) {n : Counts} {b : Marks} (hn : regular n)
    (he : good (total (turn (count n b))) ∧ exactDepth (total (turn (count n b))))
    (y : ℤ) (v : Window) (u : ℝ) :
    read (-y) v (-u) (turn (count n b)) = lineScore n b y v .output u := by
  let c := turn (count n b)
  have hs : Reversed (total c) (tape c) n b := fun _ _ _ =>
    (tape_fires (count_paths hn b).turn he.1.1).trans (count_jump hn)
  rw [read_eq he, hs.score hc, neg_neg, neg_neg]

variable {Ω S : Type w} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {B : Ω → Marks} {M : S → Counts} {D : S → Marks}
  {μ : Measure Mark} [IsProbabilityMeasure μ]

/-- Read the same observable on the original counts and on the
reindexed reflected counts. Check the clock path clauses on the latter
space before using the score reader's almost sure specification. -/
lemma score_law (hc : ClockReflection.{w}) (h : Inputs μ P N B)
    (h' : Inputs (μ.map mark) Q M D) (u : ℝ) (t : Time) (y : ℤ) :
    IdentDistrib (scoreFromZero M D .output u y t)
      (scoreFromZero N B .output (-u) (-y) t) Q P := by
  let X := fun ω => count (N ω) (B ω)
  let Y := fun ω => turn (count (M ω) (D ω))
  have law : IdentDistrib X Y P Q := (hc.2 μ).2 Ω P N B h S Q M D h'
  have my : Measurable Y := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun g =>
      Measurable.of_eval fun t => ?_
    exact (count_meas (anchor a g) (mark g) t).comp (h'.1.1.prodMk h'.2.1)
  have ht : IdentDistrib N (total ∘ Y) P Q := by
    have e : total ∘ X = N := funext fun _ => total_count _ _
    exact e ▸ (law.comp total_meas : IdentDistrib (total ∘ X) (total ∘ Y) P Q)
  have hr := transport_clocks h.1 (total_meas.comp my) ht
    ((regular_ae h'.1).mono fun ω hw => (count_paths hw (D ω)).turn.total)
  have l := law.symm.comp (read_meas (-y) (initialWindow t) (-u))
  refine (IdentDistrib.of_ae_eq l.aemeasurable_fst ?_).symm.trans
    (l.trans (IdentDistrib.of_ae_eq l.aemeasurable_snd ?_))
  · filter_upwards [regular_ae h'.1, search_event hr] with ω hn he
    exact reflected hc hn he y _ u
  · filter_upwards [search_event h.1] with ω hn
    exact original hn _ _ _

/-- K3c takes K3b explicitly. Both speeds are computed in the original
physical time units, with no normalization by the clock factor. -/
theorem scoresFromReflection : ScoresFromReflection.{w} := by
  intro hc ν _ Ω₁ _ P₁ _ N₁ B₁ h₁ Ω₂ _ P₂ _ N₂ B₂ h₂ u
  refine ⟨?_, score_law hc h₁ h₂ u⟩
  unfold velocity lineSpeed
  simp only [fun t => (score_law hc h₁ h₂ u t 0).integral_eq, neg_zero]

end TetrominoDeposition.Sh.Mirror
