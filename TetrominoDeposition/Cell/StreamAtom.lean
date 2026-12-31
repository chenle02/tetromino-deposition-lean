/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WordWeights
public import TetrominoDeposition.Cell.LabelSlice
public import Mathlib.Data.List.OfFn
public import TetrominoDeposition.Cell.BackwardLabels

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {K : Ω → Time → ℕ} {X : Ω → ℕ → Label L} {U V W : List (Label L)}

omit [NeZero L] in
lemma back_eq (Y : ℕ → Label L) (U : List (Label L)) :
    chunk Y 0 U.length = U ↔ back U.length Y = U.get := by
  rw [← List.ofFn_inj, List.ofFn_get, back_list]
  simp [chunk]

omit [IsProbabilityMeasure P] in
lemma word_atom (hx : Ring.IID P (labelLaw L α) X) (U : List (Label L)) :
    P.real ((back U.length ∘ X) ⁻¹' {U.get}) = labelWeight α U := by
  have hm := back_law hx U.length
  rw [measureReal_def,← Measure.map_apply_of_aemeasurable hm.aemeasurable
    (measurableSet_singleton _),hm.map_eq,Measure.pi_singleton,ENNReal.toReal_prod,
    ← Fin.prod_ofFn]
  have he := List.ofFn_getElem_eq_map U (fun z => (labelLaw L α).real {z})
  exact congrArg List.prod he

lemma group_meas [MeasurableSpace (List (Label L))] (hx : Measurable X) (a b : Ω → ℕ) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun ω => chunk (X ω) (a ω) (b ω)) := by
  have hc : ∀ j k : ℕ, Measurable fun ω => chunk (X ω) j k := by
    intro j k
    let F : Ω → Fin k → Label L := fun ω => back k (fun i => X ω (j+i))
    have hf : Measurable F := (back_meas k).comp (Measurable.of_eval fun _ => hx.eval)
    have he : (fun ω => chunk (X ω) j k) = (fun x : Fin k → Label L => List.ofFn x) ∘ F := by
      funext ω
      exact (back_list k (fun i => X ω (j+i))).symm
    rw [he]
    exact (measurable_of_countable _).comp hf
  have hh : Measurable (fun z : Ω × (ℕ × ℕ) => chunk (X z.1) z.2.1 z.2.2) :=
    measurable_from_prod_countable_left fun p => hc p.1 p.2
  exact hh.comp (measurable_id.prodMk (ha.prodMk hb))

end Competition

end TetrominoDeposition.Cell
