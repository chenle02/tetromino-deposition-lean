/-
Le Chen. P:sh-chord A4b. The exact restart prefix through the right endpoint. Book, Chapters
14 and 20. Adapted from Cell/StripReadbackPrefix, StripReadbackRows.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Refresh
public import TetrominoDeposition.Cell.StripAverageLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (SlideList undoSlides endsBy takeRows stripAverage rowMean ramp_pull select_meas)

namespace Marked

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

open MarkReplace (attachFilm roll slide turnEarly early late late_attach early_attach
  attach_early roll_early attach_late late_add refresh)
open MarkReplace.Counting (attach_refine attach_chain refresh_overwrite slide_attach)

variable {l : Time} {v : SlideList}

lemma slide_cut {t s : Time} (h : t+s ≤ l) (z : ℤ) (f g : Film) :
    slide t s z (attachFilm l f g) = attachFilm l (slide t s z f) g := by
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  have hs : slide t s z f =
      attachFilm (t+s) (attachFilm t f (roll z (late t f))) (late (t+s) f) := by
    erw [attach_chain, slide, turnEarly, late_add]
  erw [attach_refine (t+s) d f g, attach_refine t s f, slide_attach, hs,
    attach_chain (t+s) d, attach_chain t s]

lemma wind_cut (hv : endsBy v l) (f g : Film) :
    windFilm v (attachFilm l f g) = attachFilm l (windFilm v f) g := by
  induction v generalizing f with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨t,s,z⟩ := p
    have h : t+s ≤ l := hv (t,s,z) (by simp)
    erw [windFilm, slide_cut h, windFilm, ih (fun p hp => hv p (List.mem_cons_of_mem _ hp))]
    rfl

lemma wind_prefix (hv : endsBy v l) {f g : Film} (h : early l f = early l g) :
    early l (windFilm v f) = early l (windFilm v g) := by
  have e : f = attachFilm l g (late l f) := by
    erw [← attach_early l g, ← h, attach_early, attach_late]
  conv_lhs => erw [e, wind_cut hv, early_attach]

lemma undo_ends (hv : endsBy v l) : endsBy (undoSlides v) l := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact hv q (List.mem_reverse.mp hq)

/-- The new tape is recovered through l, including its right endpoint. -/
lemma restart_prefix (hv : endsBy v l) (a : Time) (f g : Film) :
    early l (windFilm v (late a (refreshChild a l v f g))) = early l g := by
  erw [refreshChild_eq, refresh, late_attach, wind_cut hv, wind_undo, early_attach]

lemma splice_prefix (l : Time) (S : Set ℤ) (f g : Film) :
    early l (spliceRows S (f,g)) = spliceRows S (early l f, early l g) := by
  apply Subtype.ext
  change atCut l (tape (spliceRows S (f,g))) = tape (spliceRows S (early l f, early l g))
  rw [spliceRows_tape, spliceRows_tape]
  apply Prod.ext
  · funext i t
    by_cases hi : i ∈ S <;> simp [early, atCut, stopped, takeRows, tape, hi]
  funext p
  by_cases hp : p.1 ∈ S <;> simp [early, atCut, stopped, takeRows, tape, hp]

/-- The same insertion overwrites either exterior if its fresh inputs
agree through the end of the child. -/
lemma overwrite (hv : endsBy v l) (a : Time) (f g : Film)
    {p q : Film} (hp : early l p = early l q) :
    readChild a l v (refreshChild a l v f g) (tape p) =
      readChild a l v f (tape q) := by
  have e : refreshChild a l v (refreshChild a l v f g) p = refreshChild a l v f q := by
    erw [refreshChild_eq, refreshChild_eq, refreshChild_eq, refresh_overwrite, refresh, ← attach_early l (windFilm _ p),
      wind_prefix (undo_ends hv) hp, attach_early]
    rfl
  rw [← refreshChild_tape, ← refreshChild_tape, e]

lemma translated (hv : endsBy v l) (a : Time) (f g h : Film)
    (S : Set ℤ) (W L : ℕ) (Z : Catalogue → ℝ) :
    let X := refreshChild a l v f g
    let V := fun e => stripAverage W L (Z ∘ readChild a l v e)
    V X (takeRows S (tape (windFilm v (late a X))) (tape h)) =
      V f (takeRows S (tape g) (tape h)) := by
  intro X V
  unfold V stripAverage
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  let k := -(j*(W:ℤ))
  rw [← spliceRows_tape S (windFilm v (late a X), h), ← spliceRows_tape S (g,h)]
  change Z (readChild a l v X (tape (roll k (spliceRows S (windFilm v (late a X), h))))) =
    Z (readChild a l v f (tape (roll k (spliceRows S (g,h)))))
  apply congrArg Z
  apply overwrite hv
  erw [← roll_early, ← roll_early, splice_prefix, splice_prefix, restart_prefix hv]

lemma row_pull {ρ : Measure Film} {μ : Measure Catalogue}
    (ht : MeasurePreserving tape ρ μ) (S : Set ℤ) {V : Catalogue → ℝ}
    (hV : Measurable V) (x : Catalogue) :
    rowMean μ S V x = ∫ h, V (takeRows S x (tape h)) ∂ρ := by
  have hm : Measurable (fun y => V (takeRows S x y)) :=
    hV.comp ((select_meas S).comp (measurable_const.prodMk measurable_id))
  exact (ramp_pull ht hm.aemeasurable).integral_eq.symm

lemma row_read {ρ : Measure Film} {μ : Measure Catalogue}
    (ht : MeasurePreserving tape ρ μ) (hv : endsBy v l) (a : Time)
    (W L : ℕ) (Z : Catalogue → ℝ) (f g : Film) (S : Set ℤ) :
    let X := refreshChild a l v f g
    let V := fun e => stripAverage W L (Z ∘ readChild a l v e)
    (∀ e, Measurable (V e)) →
    rowMean μ S (V X) (tape (windFilm v (late a X))) =
      rowMean μ S (V f) (tape g) := by
  intro X V hm
  rw [row_pull ht S (hm X), row_pull ht S (hm f)]
  exact integral_congr_ae (Eventually.of_forall fun h => translated hv a f g h S W L Z)

end Marked

end TetrominoDeposition.Sh.Link
