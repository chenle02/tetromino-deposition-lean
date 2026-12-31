/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.KeyVisits
public import TetrominoDeposition.Cell.CandidateRecord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {L : ℕ} [NeZero L] {n : Counts} {t u : Time} {i : ZMod L} {j k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

def rowLaw (α : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ => bernoulliMeasure true false α

instance (α : unitInterval) : IsProbabilityMeasure (rowLaw α) := by
  unfold rowLaw
  infer_instance

def selected (A : ℕ → ZMod L) (b : Bits) (k : ℕ) := b (keyAt A k)

lemma selected_meas (L : ℕ) [NeZero L] :
    Measurable fun p : (ℕ → ZMod L) × Bits => selected p.1 p.2 := by
  refine Measurable.of_eval fun k => ?_
  have he : Measurable fun p : Key × Bits => p.2 p.1 :=
    measurable_from_prod_countable_right fun j => measurable_pi_apply j
  exact he.comp (((key_meas k).comp measurable_fst).prodMk measurable_snd)

lemma selected_preserving (A : ℕ → ZMod L) (α : unitInterval) :
    MeasurePreserving (selected A) (coinLaw α) (rowLaw α) := by
  have hm : Measurable (selected A) :=
    (selected_meas L).comp (measurable_const.prodMk measurable_id)
  have he : HasLaw (selected A) (rowLaw α) (coinLaw α) :=
    ((coin_iid α).precomp (key_inj A)).hasLaw_infinitePi
      (fun k => (coin_eval α _).hasLaw) hm.aemeasurable
  exact ⟨hm,he.map_eq⟩

lemma row_iid {Y : Ω → ℕ → Bool} (hy : MeasurePreserving Y P (rowLaw α)) :
    Ring.IID P (bernoulliMeasure true false α) Y := by
  have hl (j : ℕ) : HasLaw (fun ω => Y ω j) (bernoulliMeasure true false α) P :=
    ((eval_preserving (bernoulliMeasure true false α) j).comp hy).hasLaw
  exact ⟨hy.measurable,(iIndepFun_iff_hasLaw_Pi_infinitePi hl
    hy.measurable.aemeasurable).mpr hy.hasLaw,hl⟩

end Competition

end TetrominoDeposition.Cell
