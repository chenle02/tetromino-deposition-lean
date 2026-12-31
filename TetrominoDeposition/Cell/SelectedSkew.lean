/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.SelectedLabels
public import TetrominoDeposition.Cell.LabelRank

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

lemma chosen_meas (L : ℕ) [NeZero L] : Measurable (chosen L) :=
  (Ring.anchor_meas L).comp (Ring.sites_meas L)

lemma combined_meas (L : ℕ) [NeZero L] : Measurable (combined L) :=
  (Ring.total_meas L).comp (Ring.sites_meas L)

/-- The row of marks remains independent of all the count histories. -/
lemma selected_joint (L : ℕ) [NeZero L] (h : MarkedClocks α P N B) :
    let Y := fun ω => selected (chosen L (N ω)) (B ω)
    Ring.IID P (bernoulliMeasure true false α) Y ∧ IndepFun N Y P := by
  intro Y
  let μ := P.map N
  have hm : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff h.1.1.aemeasurable).mpr inferInstance
  have hc : MeasurePreserving (fun ω => (N ω,B ω)) P (μ.prod (coinLaw α)) := by
    refine ⟨h.1.1.prodMk h.2.1,?_⟩
    rw [h.2.2.1.map_prod_eq_prod_map_map h.1.1.aemeasurable h.2.1.aemeasurable,
      iid_bits_map h.2.1 h.2.2.2.1 h.2.2.2.2]
  have hs : MeasurePreserving (fun p : Counts × Bits => (p.1, selected (chosen L p.1) p.2))
      (μ.prod (coinLaw α)) (μ.prod (rowLaw α)) := by
    refine (MeasurePreserving.id μ).skew_product (g:=fun n => selected (chosen L n))
      ((selected_meas L).comp (((chosen_meas L).comp measurable_fst).prodMk measurable_snd)) ?_
    exact Eventually.of_forall fun n => (selected_preserving _ _).map_eq
  have hj : MeasurePreserving (fun ω => (N ω,Y ω)) P (μ.prod (rowLaw α)) := hs.comp hc
  have hy : MeasurePreserving Y P (rowLaw α) := measurePreserving_snd.comp hj
  have hn : HasLaw N μ P := hasLaw_map h.1.1.aemeasurable
  exact ⟨row_iid hy,(indepFun_iff_hasLaw_prodMk_prod hn hy.hasLaw).mpr hj.hasLaw⟩

end Competition

end TetrominoDeposition.Cell
