/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.Prepend
public import TetrominoDeposition.Cell.SeparateRest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → E} {X : Ω → ℝ × ℤ}
  {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def picked (g : ℤ → E → Gains m) (x : (ℝ × ℤ) × E) := (x.1.1,g x.1.2 x.2)

lemma picked_meas {g : ℤ → E → Gains m} (hg : ∀ i, Measurable (g i)) :
    Measurable (picked g) := by
  have h : Measurable (fun p : E × ℤ => g p.2 p.1) := measurable_from_prod_countable_left hg
  exact measurable_fst.fst.prodMk (h.comp (measurable_snd.prodMk measurable_fst.snd))

/-- The second component of the first observation selects a function
of an independent field. Only the common law of those functions matters. -/
lemma picked_law {g : ℤ → E → Gains m} (hg : ∀ i, Measurable (g i))
    (mx : AEMeasurable X P) (my' : AEMeasurable Y P) (h : IndepFun X Y P)
    (hx : P.map (Prod.fst ∘ X) = ν) (hy : ∀ i, P.map (g i ∘ Y) = draws m ν) :
    HasLaw (fun ω => Fin.cons (X ω).1 (g (X ω).2 (Y ω)) : Ω → Gains (m+1)) (draws (m+1) ν) P := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff my').mpr inferInstance
  have := draws_prob m ν
  have he : ((P.map X).prod (P.map Y)).map (picked g) =
      ((P.map X).prod (draws m ν)).map (Prod.map Prod.fst id) := by
    refine map_by_sections (picked_meas hg) (measurable_fst.prodMap measurable_id) fun x => ?_
    have e : (P.map Y).map (g x.2) = draws m ν :=
      (AEMeasurable.map_map_of_aemeasurable (hg _).aemeasurable my').trans (hy _)
    rw [← e]
    have mk : Measurable (fun z : Gains m => (x.1,z)) :=
      measurable_const.prodMk measurable_id
    exact (Measure.map_map mk (hg x.2)).symm
  have mxy := mx.prodMk my'
  have mp := (picked_meas hg).comp_aemeasurable mxy
  refine ⟨(prepend_meas m).comp_aemeasurable mp,?_⟩
  change P.map (prepend m ∘ (picked g ∘ fun ω => (X ω,Y ω))) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (prepend_meas m).aemeasurable mp,
    ← AEMeasurable.map_map_of_aemeasurable (picked_meas hg).aemeasurable mxy,
    h.map_prod_eq_prod_map_map mx my',he,← Measure.map_prod_map _ _ measurable_fst measurable_id,
    Measure.map_id,AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable mx,hx,
    prepend_law]

end TetrominoDeposition.Cell
