/-
Le Chen. The lifted chronological letters and their independence of the count. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.Lift.Closure
public import TetrominoDeposition.Ring.SplitRanks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Ring.WeakSign

open Graphical Lift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval}

lemma letter_law {M : ℕ} [NeZero M] (h : MarkedClocks α P N B) :
    IID P (letterLaw M (Cell.cellLaw α)) (fun ω => letter M (N ω) (B ω)) ∧
    IndepFun (total ∘ sites M ∘ N) (fun ω => letter M (N ω) (B ω)) P := by
  obtain ⟨_,hi,hk⟩ := colourRanks_law M h
  let φ : ZMod M × Bool → Letter M := Prod.map id Cell.cell
  have hm : Measurable φ := measurable_id.prodMap (measurable_of_countable Cell.cell)
  have hl : HasLaw φ (letterLaw M (Cell.cellLaw α))
      ((uniformOn (univ : Set (ZMod M))).prod (bernoulliMeasure true false α)) := by
    refine ⟨hm.aemeasurable,?_⟩
    unfold φ letterLaw Cell.cellLaw
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_of_countable Cell.cell),
      Measure.map_id, map_bernoulliMeasure]
  have ms : Measurable (fun x : ℕ → ZMod M × Bool => fun k => φ (x k)) :=
    Measurable.of_eval fun k => hm.comp (measurable_pi_apply k)
  exact ⟨⟨ms.comp hi.1,hi.2.1.comp (fun _ => φ) (fun _ => hm),
    fun k => hl.comp (hi.2.2 k)⟩,hk.comp measurable_id ms⟩

end TetrominoDeposition.Ring.WeakSign
