/-
Le Chen. The letters of the ring word form an IID stream of the cell law,
independent of the total count path.
-/
module

public import TetrominoDeposition.Ring.UpperLoss.Target
public import TetrominoDeposition.Ring.SplitRanks
public import TetrominoDeposition.Ring.Lift.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Ring.UpperLoss

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits}

/-- The letter read from a colour rank: its site and the cell of its bit. -/
def toLetter (L : ℕ) (z : Sources L) : Letter L := (z.1, Cell.cell z.2)

lemma toLetter_meas (L : ℕ) [NeZero L] : Measurable (toLetter L) :=
  measurable_of_countable _

/-- The rank law maps to the letter law of the cell law. -/
lemma toLetter_law (L : ℕ) [NeZero L] (α : unitInterval) :
    HasLaw (toLetter L) (letterLaw L (Cell.cellLaw α))
      ((uniformOn (univ : Set (ZMod L))).prod (bernoulliMeasure true false α)) := by
  refine ⟨(toLetter_meas L).aemeasurable, ?_⟩
  have hc : Measurable Cell.cell := measurable_of_countable _
  have he : toLetter L = Prod.map id Cell.cell := rfl
  rw [he, ← Measure.map_prod_map _ _ measurable_id hc, Measure.map_id,
    map_bernoulliMeasure]
  rfl

/-- The chronological letters of `Lift.word`, as a stream. -/
def letters (L : ℕ) [NeZero L] (N : Ω → Counts) (M : Ω → Cell.Bits) (ω : Ω) (k : ℕ) :
    Letter L :=
  Lift.letter L (N ω) (M ω) k

omit [MeasurableSpace Ω] in
lemma word_eq (L : ℕ) [NeZero L] (N : Ω → Counts) (M : Ω → Cell.Bits) (ω : Ω) (t : Time) :
    Lift.word L (N ω) (M ω) t = (List.range (total (sites L (N ω)) t)).map (letters L N M ω) :=
  rfl

lemma letters_law (L : ℕ) [NeZero L] (hm : MarkedClocks α P N M) :
    IID P (letterLaw L (Cell.cellLaw α)) (letters L N M) ∧
      IndepFun (total ∘ (sites L ∘ N)) (letters L N M) P := by
  obtain ⟨-, hx, hi⟩ := colourRanks_law L hm
  have mg := toLetter_meas L
  have hl := toLetter_law L α
  have ms : Measurable (fun z : ℕ → Sources L => fun k => toLetter L (z k)) :=
    Measurable.of_eval fun k => mg.comp (measurable_pi_apply k)
  have he : letters L N M = fun ω k => toLetter L (colourRanks L (N ω) (M ω) k) := rfl
  rw [he]
  exact ⟨⟨ms.comp hx.1, hx.2.1.comp (fun _ => toLetter L) (fun _ => mg),
    fun k => hl.comp (hx.2.2 k)⟩, hi.comp measurable_id ms⟩

end TetrominoDeposition.Ring.UpperLoss
