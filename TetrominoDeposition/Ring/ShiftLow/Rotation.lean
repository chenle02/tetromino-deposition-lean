/-
Le Chen. Rotation of the entire flat height profile with site-local marks. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ShiftLow.Target
public import TetrominoDeposition.Ring.ModelClosure
public import TetrominoDeposition.Ring.SplitRanks
public import TetrominoDeposition.Ring.ConditionalReturn.Interval

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Intervals

open Graphical Lift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]

/-- Pass from the site and bit at each rank to the corresponding ring letter.
Independence of the full count path survives this coordinatewise map. -/
private lemma marked_letters (L : ℕ) [NeZero L] (hm : MarkedClocks α P N M) :
    IID P (letterLaw L (Cell.cellLaw α)) (fun ω => letter L (N ω) (M ω)) ∧
    IndepFun (total ∘ sites L ∘ N) (fun ω => letter L (N ω) (M ω)) P := by
  obtain ⟨_,hz,hi⟩ := colourRanks_law L hm
  let f : ZMod L × Bool → Letter L := Prod.map id Cell.cell
  have mf : Measurable f := measurable_id.prodMap (measurable_of_countable Cell.cell)
  have hf : HasLaw f (letterLaw L (Cell.cellLaw α))
      ((uniformOn (univ : Set (ZMod L))).prod (bernoulliMeasure true false α)) := by
    refine ⟨mf.aemeasurable,?_⟩
    unfold f letterLaw Cell.cellLaw
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_of_countable Cell.cell),
      Measure.map_id, map_bernoulliMeasure]
  have ms : Measurable (fun z : ℕ → Sources L => fun j => f (z j)) :=
    Measurable.of_eval fun j => mf.comp (measurable_pi_apply j)
  exact ⟨⟨ms.comp hz.1, hz.2.1.comp (fun _ => f) (fun _ => mf),
    fun j => hf.comp (hz.2.2 j)⟩, hi.comp measurable_id ms⟩

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- The starting time is translated by the single-window law. Then
rotate all heights together at the common launch count. -/
lemma rotated_window (hm : MarkedClocks α P N M) (hL : 3 ≤ L)
    {s t : Time} (hst : s ≤ t) (z : ZMod L) :
    IdentDistrib (fun ω => rotate z (run (Returns.sliceWord L (N ω) (M ω) s t) 0))
      (fun ω => run (word L (N ω) (M ω) (t-s)) 0) P P := by
  obtain ⟨hz,hi⟩ := marked_letters L hm
  have mk := (colourRanks_law L hm).1
  have stats := statistics_height (wordDynamics hL) (cell_admissible hL α) hz
    (T := fun ω => total (sites L (N ω)) (t-s)) mk.eval
    (hi.comp (measurable_pi_apply (t-s)) measurable_id)
    (poisson_memLp mk.eval (total_law L hm.1 (t-s)))
  have mf : Measurable (fun w : List (Letter L) => rotate z (run w 0)) :=
    measurable_of_countable _
  exact ((Returns.word_law L hm hst).comp mf).trans (stats.2.1 z)

end TetrominoDeposition.Ring.Intervals
