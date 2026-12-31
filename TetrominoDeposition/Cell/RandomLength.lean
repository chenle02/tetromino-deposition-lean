/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.BackwardSection
public import TetrominoDeposition.Cell.SeparateRest
public import TetrominoDeposition.Cell.WordLawClosure
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {d : ℤ} {L : ℕ} [NeZero L] {p : Race}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {K : Ω → ℕ} {X : Ω → ℕ → Label L}
lemma readAt_joint (mk : Measurable K) (mx : Measurable X) (hi : IndepFun K X P)
    (f g : List (Label L) → ℝ)
    (he : ∀ m : ℕ, (P.map X).map (fun x => readAt f (m,x)) =
      (P.map X).map (fun x => readAt g (m,x))) :
    IdentDistrib (fun ω => readAt f (K ω,X ω)) (fun ω => readAt g (K ω,X ω)) P P := by
  let pair := fun ω => (K ω,X ω)
  have mp : Measurable pair := mk.prodMk mx
  have eq : P.map pair = (P.map K).prod (P.map X) :=
    hi.map_prod_eq_prod_map_map mk.aemeasurable mx.aemeasurable
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff mx.aemeasurable).mpr inferInstance
  refine ⟨((readAt_meas f).comp mp).aemeasurable,((readAt_meas g).comp mp).aemeasurable,?_⟩
  change P.map (readAt f ∘ pair) = P.map (readAt g ∘ pair)
  rw [← Measure.map_map (readAt_meas f) mp, ← Measure.map_map (readAt_meas g) mp,eq]
  exact map_by_sections (readAt_meas f) (readAt_meas g) he

lemma supplied_law {N : Ω → Counts} {B : Ω → Bits} (h : MarkedClocks α P N B)
    (d : ℤ) (L : ℕ) [NeZero L] (p : Race) (t : Time) (F : List Letter → ℝ) :
    IdentDistrib (fun ω => F (moved d L p (supplied d L (N ω) (B ω) t)))
      (fun ω => F (raw d L (N ω) (B ω) t)) P P := by
  obtain ⟨mk,hx,hi,_⟩ := (lineWordLaw L).2 α Ω P _ _ (shifted_inputs h d)
  exact readAt_joint mk.eval hx.1 (hi.comp (measurable_pi_apply t) measurable_id)
    (fun w => F (moved d L p (w.map (decode d)))) (fun w => F (w.map (locateLabel d)))
    (fun m => word_section d p hx m F)

end Competition

end TetrominoDeposition.Cell
