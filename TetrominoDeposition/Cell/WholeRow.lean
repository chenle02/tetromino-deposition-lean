/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.MovingRowsTarget
public import TetrominoDeposition.Cell.ClipTranslationsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {c ν a w x y : ℝ} {r v : Time} {o p q z : ℤ} {e : Mark}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

abbrev FullRow := (Time → ℕ) × (ℕ → Mark)

def wholeRow (a : ℤ) (x : Catalogue) : FullRow := (x.1 a,fun k => x.2 (a,k))

lemma whole_meas (a : ℤ) : Measurable (wholeRow a) :=
  measurable_fst.eval.prodMk (Measurable.of_eval fun _ => measurable_snd.eval)

lemma whole_indep (hc : MarkedClocks α P N M) :
    iIndepFun (fun a ω => wholeRow a (N ω,marks (M ω))) P := by
  let J := fun p : (Time → ℕ) × (ℕ → Bool) => (p.1,fun k => cell (p.2 k))
  have h : Measurable J :=
    measurable_fst.prodMk (Measurable.of_eval fun _ =>
      (measurable_of_countable cell).comp measurable_snd.eval)
  exact (site_inputs hc).comp (fun _ => J) (fun _ => h)

lemma whole_push (hc : MarkedClocks α P N M) :
    let D := fun ω => (N ω,marks (M ω))
    iIndepFun wholeRow (P.map D) := by
  intro D
  have hm : Measurable D := record_meas (cell_inputs hc)
  have h : IsProbabilityMeasure (P.map D) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hd : IdentDistrib D id P (P.map D) :=
    ⟨hm.aemeasurable,measurable_id.aemeasurable,Measure.map_id.symm⟩
  exact carry_independence hm measurable_id hd wholeRow whole_meas (whole_indep hc)

end Chord

end TetrominoDeposition.Cell
