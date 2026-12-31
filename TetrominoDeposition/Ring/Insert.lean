/-
Le Chen. One extra arrival on a specified anchor of the ring. Book, Chapters 4 and 17.
-/
module

public import TetrominoDeposition.Ring.CountLaw
public import TetrominoDeposition.Cell.Uncoloured
public import TetrominoDeposition.Cell.InsertClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ}

/-- Insert at i, counting the new launch already at time u. -/
def plant (i : ZMod L) (u : Time) (c : SiteCounts L) : SiteCounts L :=
  fun b t => c b t + if i = b ∧ u ≤ t then 1 else 0

lemma plant_meas (i : ZMod L) :
    Measurable (fun z : Time × SiteCounts L => plant i z.1 z.2) := by
  refine Measurable.of_eval fun b => Measurable.of_eval fun t => ?_
  unfold plant
  have m : Measurable (fun z : Time × SiteCounts L => z.2 b t) := measurable_snd.eval.eval
  refine m.add (Measurable.ite ?_ measurable_const measurable_const)
  by_cases he : i = b
  · simpa [he] using (measurableSet_le (measurable_fst (β := SiteCounts L))
      (measurable_const (a := t)))
  · simp [he]

variable [NeZero L]

/-- Restriction to the representatives commutes with insertion. -/
lemma sites_insert (i : ZMod L) (u : Time) (x : Cell.ClockField) :
    sites L (Cell.uncolour (Cell.insertAt (i.val,true) u x)) =
      plant i u (sites L (Cell.uncolour x)) := by
  funext b t
  have he : (((i.val : ℤ),true) = ((b.val : ℤ),true)) ↔ i = b := by
    constructor
    · intro e
      apply ZMod.val_injective L
      exact Int.ofNat_inj.mp (congrArg Prod.fst e)
    · rintro rfl
      rfl
  simp only [sites, Cell.uncolour, Cell.insertAt, plant, he]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

/-- Count all ways of distinguishing one launch at i. The test sees the
whole ring clock record, with the distinguished point included. -/
lemma ring_insertion (h : Inputs μ P N B) (i : ZMod L) (T : Time)
    (F : SiteCounts L × Time → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, ∑ k ∈ Finset.range (N ω i.val T),
      F (sites L (N ω), arrival (N ω) i.val T k) ∂P) =
    ∫⁻ u in Ioc (0 : ℝ) (T : ℝ), ∫⁻ ω,
      F (plant i u.toNNReal (sites L (N ω)),u.toNNReal) ∂P := by
  let X := fun ω => Cell.fieldOf (N ω) (fun _ => true)
  let G := fun z : Cell.ClockField × Time => F (sites L (Cell.uncolour z.1),z.2)
  have mg : Measurable G :=
    hF.comp (((sites_meas L).comp (Cell.uncolour_meas.comp measurable_fst)).prodMk measurable_snd)
  have eq := (Cell.insertion 1 Ω P N (fun _ _ => true) (Cell.all_true h)
    (i.val,true) T).2 G mg
  change (∫⁻ ω, ∑ k ∈ Finset.range (Cell.uncolour (X ω) i.val T),
      F (sites L (Cell.uncolour (X ω)), arrival (Cell.uncolour (X ω)) i.val T k) ∂P) =
    ((1 : ℝ≥0) : ℝ≥0∞) * ∫⁻ u in Ioc (0 : ℝ) (T : ℝ), ∫⁻ ω,
      F (sites L (Cell.uncolour (Cell.insertAt (i.val,true) u.toNNReal (X ω))),u.toNNReal) ∂P
    at eq
  simpa only [sites_insert, X, Cell.uncolour_true, ENNReal.coe_one, one_mul] using eq

end TetrominoDeposition.Ring
