/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.SelectedSkew
public import TetrominoDeposition.Ring.PairLaw
public import TetrominoDeposition.Cell.OneCellLaw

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

omit [NeZero L] in
lemma pair_indep {K : Ω → Time → ℕ} {A : Ω → ℕ → ZMod L} {Y : Ω → ℕ → Bool}
    (mk : Measurable K) (ma : Measurable A) (my : Measurable Y)
    (ha : IndepFun K A P) (hy : IndepFun (fun ω => (K ω,A ω)) Y P) :
    IndepFun K (fun ω k => (A ω k,Y ω k)) P := by
  have hk := hasLaw_map (mk.aemeasurable (μ := P))
  have hx := hasLaw_map (ma.aemeasurable (μ := P))
  have hr := hasLaw_map (my.aemeasurable (μ := P))
  have hs : IndepFun A Y P := hy.comp measurable_snd measurable_id
  have h : IndepFun K (fun ω => (A ω,Y ω)) P := by
    refine (indepFun_iff_hasLaw_prodMk_prod hk (hs.hasLaw_prod hx hr)).mpr ?_
    exact (measurePreserving_prodAssoc _ _ _).hasLaw.comp
      (hy.hasLaw_prod (ha.hasLaw_prod hk hx) hr)
  have mg : Measurable fun z : (ℕ → ZMod L) × (ℕ → Bool) => fun k => (z.1 k,z.2 k) :=
    Measurable.of_eval fun _ => measurable_fst.eval.prodMk measurable_snd.eval
  exact h.comp measurable_id mg

lemma label_joint (L : ℕ) [NeZero L] (h : MarkedClocks α P N B) :
    let K := combined L ∘ N
    let X := fun ω => labelStream (chosen L (N ω)) (B ω)
    Ring.IID P (labelLaw L α) X ∧ IndepFun K X P := by
  intro K X
  let A := chosen L ∘ N
  let Y := fun ω => selected (A ω) (B ω)
  obtain ⟨hy,hi⟩ := selected_joint L h
  obtain ⟨ha,hk⟩ := Ring.uniform_anchors L (cell_inputs h)
  have ht : IndepFun A Y P := hi.comp (chosen_meas L) measurable_id
  have he : IndepFun (fun ω => (K ω,A ω)) Y P :=
    hi.comp ((combined_meas L).prodMk (chosen_meas L)) measurable_id
  refine ⟨⟨Measurable.of_eval fun k => ha.1.eval.prodMk hy.1.eval,
    join_rows ha.1 hy.1 ha.2.1 hy.2.1 ht, fun k => ?_⟩,
    pair_indep ((combined_meas L).comp h.1.1) ha.1 hy.1 hk he⟩
  exact (ht.comp (measurable_pi_apply k) (measurable_pi_apply k)).hasLaw_prod
    (ha.2.2 k) (hy.2.2 k)

end Competition

end TetrominoDeposition.Cell
