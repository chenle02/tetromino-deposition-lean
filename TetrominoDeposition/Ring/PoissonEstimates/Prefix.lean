/-
Le Chen. The law of the whole word at one Poisson observation. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PoissonEstimates.Target
public import TetrominoDeposition.Ring.StationaryStep
public import TetrominoDeposition.Ring.ModelClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.PoissonEstimates

open Graphical Crossover
open Lift

attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits}

/-- Pass from the site and bit at each rank to the corresponding ring letter.
Independence of the full count path survives this coordinatewise map. -/
lemma marked_letters (L : ℕ) [NeZero L] (hm : MarkedClocks α P N M) :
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

private lemma read_meas (L : ℕ) [NeZero L] :
    Measurable (fun p : ℕ × Stream L => (List.range p.1).map p.2) := by
  refine measurable_from_prod_countable_right fun n => ?_
  have m : Measurable (fun z : Stream L => fun i : Fin n => z i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  simp only [prefix_list]
  exact (measurable_of_countable (fun y : Fin n → Letter L => List.ofFn y)).comp m

/-- Compare lists before applying them to any initial profile. The law holds
below the table cutoff and also for the empty word at time zero. -/
lemma prefix_law (hm : MarkedClocks α P N M) (L : ℕ) [NeZero L] (t : Time) :
    prefixLaw α P (fun ω => word L (N ω) (M ω) t) t := by
  intro S _ Q _ Z hz J _ hi hj
  obtain ⟨hy, hk⟩ := marked_letters L hm
  have left := hi.hasLaw_prod hj hz.stream
  have right := (hk.comp (measurable_pi_apply t) measurable_id).hasLaw_prod
    (total_law L hm.1 t) hy.stream
  exact (left.identDistrib right).comp (read_meas L)

end TetrominoDeposition.Ring.PoissonEstimates
