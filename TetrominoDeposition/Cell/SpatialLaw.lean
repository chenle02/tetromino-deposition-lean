/-
Le Chen. Book, Chapter 4. For the two score directions and the tie rule.
-/
module

public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Cell.ScoreTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

/-- Extend Cell.input_law's independent family calculation to a fixed
catalogue law. The arrival number at a site is unchanged by translation. -/
lemma catalogue_input_shift (h : Inputs μ P N B) (d : ℤ) :
    IdentDistrib (fun ω => (shift d (N ω),shiftMarks d (B ω))) (fun ω => (N ω,B ω)) P P := by
  obtain ⟨hN,hB,hNB,hBi,hBl⟩ := h
  have f : Measurable (shift d : Counts → Counts) :=
    Measurable.of_eval fun i => measurable_pi_apply (i+d)
  have g : Measurable (shiftMarks d) :=
    Measurable.of_eval fun p => measurable_pi_apply (bitShift d p)
  have c : IdentDistrib (fun ω => shift d (N ω)) N P P :=
    independent_family (hN.2.2.1.precomp (g := fun i => i+d) (fun _ _ => add_right_cancel))
      hN.2.2.1 (fun _ => hN.1.eval) (fun _ => hN.1.eval) fun i => site_law hN hN (i+d) i
  have b : IdentDistrib (fun ω => shiftMarks d (B ω)) B P P :=
    independent_family (hBi.precomp (bitShift_inj d)) hBi (fun _ => hB.eval)
      (fun _ => hB.eval) fun i => (hBl _).map_eq.trans (hBl i).map_eq.symm
  refine ⟨(c.aemeasurable_fst.prodMk b.aemeasurable_fst),
    (hN.1.prodMk hB).aemeasurable,?_⟩
  rw [(hNB.comp f g).map_prod_eq_prod_map_map c.aemeasurable_fst b.aemeasurable_fst,
    hNB.map_prod_eq_prod_map_map hN.1.aemeasurable hB.aemeasurable]
  exact congrArg₂ Measure.prod c.map_eq b.map_eq

end TetrominoDeposition.Cell
