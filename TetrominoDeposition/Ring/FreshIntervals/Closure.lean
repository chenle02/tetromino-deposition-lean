/-
Le Chen. Independent fresh words and replacement on the product space. Book L:rc-late, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.FreshIntervals.Joint
public import TetrominoDeposition.Ring.FreshIntervals.Partition
public import TetrominoDeposition.Ring.FreshIntervals.Exchange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring

open Graphical

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- The complete partition law, concatenation and a one-block exchange. -/
theorem freshIntervals.{u} : FreshIntervals.{u} := by
  intro α
  refine ⟨Cell.bits_exist α,?_⟩
  intro Ω _ P _ N M hm L _ k t ht W Z Q
  have h (i : Fin k) : IdentDistrib (fun ω => W ω i) (Z i) P P :=
    Returns.word_law L hm (ht (Fin.castSucc_le_succ i))
  have hj := Intervals.joint L hm ht
  have hl (i : Fin k) : HasLaw (fun ω => W ω i) (P.map (Z i)) P :=
    ⟨(h i).aemeasurable_fst, (h i).map_eq⟩
  have : ∀ i, IsProbabilityMeasure (P.map (Z i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (h i).aemeasurable_snd).mpr inferInstance
  refine ⟨h, hj, ⟨Measurable.of_eval fun i => Returns.slice_meas L hm _ _,
    (hj.hasLaw_pi hl).map_eq⟩, ?_, Intervals.swap_preserving (fun i => P.map (Z i))⟩
  filter_upwards [regular_ae hm.1] with ω hn
  exact Intervals.partition L hn (M ω) t ht

end TetrominoDeposition.Ring
