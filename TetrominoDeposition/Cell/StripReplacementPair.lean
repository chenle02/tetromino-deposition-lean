/-
Le Chen. Recovering a spliced child from the observed film and one copy. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripReplacementTarget
public import TetrominoDeposition.Cell.StripReadbackPrefix
public import TetrominoDeposition.Cell.StripRefreshLaw
public import TetrominoDeposition.Cell.StripFilmLaw
public import TetrominoDeposition.Cell.CombineLaws

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripReplacement

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {l : Time} {v : SlideList}

def pair (a l : Time) (v : SlideList) (p : Film × Film × Film) : Film × Film :=
  (refreshChild a l v p.1 p.2.1,p.2.2)

def changed (a l : Time) (v : SlideList) (A : Set ℤ) (e : Film × Film) : Film :=
  refreshChild a l v e.1 (spliceRows A (windFilm v (late a e.1),e.2))

open StripReadback in
lemma changed_pair (hv : endsBy v l) (a : Time) (A : Set ℤ) (p : Film × Film × Film) :
    changed a l v A (pair a l v p) = refreshChild a l v p.1 (spliceRows A p.2) := by
  obtain ⟨f,g,h⟩ := p
  let x := refreshChild a l v f g
  let y := spliceRows A (windFilm v (late a x),h)
  have he : early l y = early l (spliceRows A (g,h)) := by
    unfold y x
    rw [splice_prefix, splice_prefix, restart_prefix hv]
  change refreshChild a l v (refreshChild a l v f g) y = refreshChild a l v f _
  unfold refreshChild
  rw [refresh_overwrite, refresh, ← attach_early l (windFilm _ y),
    wind_prefix (undo_ends hv) he, attach_early]
  rfl

lemma pair_mp (hc : MarkedClocks α ρ frames flags) (a l : Time) (v : SlideList) :
    MeasurePreserving (pair a l v) (ρ.prod (ρ.prod ρ)) (ρ.prod ρ) :=
  ((refreshChild_mp hc a l v).prod (MeasurePreserving.id ρ)).comp (left_assoc ρ ρ ρ)

lemma splice_mp (hc : MarkedClocks α ρ frames flags) (A : Set ℤ) :
    MeasurePreserving (spliceRows A) (ρ.prod ρ) ρ := by
  have hμ : IsProbabilityMeasure (ρ.map tape) :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  exact spliceRows_mp ⟨tape_meas,rfl⟩ (film_rows_indep hc) A

lemma changed_mp (hc : MarkedClocks α ρ frames flags) (hv : endsBy v l)
    (a : Time) (A : Set ℤ) : MeasurePreserving (changed a l v A) (ρ.prod ρ) ρ := by
  have hx := refreshChild_mp hc a l v
  refine mp_of_first (pair_mp hc a l v) (hx.measurable.comp (measurable_fst.prodMk
    ((splice_mp hc A).measurable.comp ((((winds_mp hc v).measurable.comp
      (late_meas a)).comp measurable_fst).prodMk measurable_snd)))) ?_
  rw [show changed a l v A ∘ pair a l v =
      fun p => refreshChild a l v p.1 (spliceRows A p.2) from funext (changed_pair hv a A)]
  exact hx.comp ((MeasurePreserving.id ρ).prod (splice_mp hc A))

end StripReplacement

end TetrominoDeposition.Cell
