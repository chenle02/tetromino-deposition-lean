/-
Le Chen. Reading row means after child replacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripReadbackPrefix
public import TetrominoDeposition.Cell.LiftRamp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripReadback

variable {l : Time} {v : SlideList}

/-- The same insertion overwrites either exterior if its fresh inputs
agree through the end of the child. -/
lemma overwrite (hv : endsBy v l) (a : Time) (f g : Film)
    {p q : Film} (hp : early l p = early l q) :
    readChild a l v (refreshChild a l v f g) (tape p) =
      readChild a l v f (tape q) := by
  have e : refreshChild a l v (refreshChild a l v f g) p = refreshChild a l v f q := by
    unfold refreshChild
    rw [refresh_overwrite, refresh, ← attach_early l (windFilm _ p),
      wind_prefix (undo_ends hv) hp, attach_early]
    rfl
  rw [readChild_tape, readChild_tape, e]

lemma translated (hv : endsBy v l) (a : Time) (f g h : Film)
    (S : Set ℤ) (W L : ℕ) (Z : Counts × Bits → ℝ) :
    let X := refreshChild a l v f g
    let V := fun e => stripAverage W L (Z ∘ readChild a l v e)
    V X (takeRows S (tape (windFilm v (late a X))) (tape h)) =
      V f (takeRows S (tape g) (tape h)) := by
  intro X V
  unfold V stripAverage
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  let k := -(j*(W:ℤ))
  change Z (readChild a l v X (tape (roll k (spliceRows S (windFilm v (late a X), h))))) =
    Z (readChild a l v f (tape (roll k (spliceRows S (g,h)))))
  apply congrArg Z
  apply overwrite hv
  rw [← roll_early, ← roll_early, splice_prefix, splice_prefix, restart_prefix hv]

lemma row_pull {ρ : Measure Film} {μ : Measure Catalogue}
    (ht : MeasurePreserving tape ρ μ) (S : Set ℤ) {V : Catalogue → ℝ}
    (hV : Measurable V) (x : Catalogue) :
    rowMean μ S V x = ∫ h, V (takeRows S x (tape h)) ∂ρ := by
  have hm : Measurable (fun y => V (takeRows S x y)) :=
    hV.comp ((select_meas S).comp (measurable_const.prodMk measurable_id))
  exact (ramp_pull ht hm.aemeasurable).integral_eq.symm

lemma row_read {ρ : Measure Film} {μ : Measure Catalogue}
    (ht : MeasurePreserving tape ρ μ) (hv : endsBy v l) (a : Time)
    (W L : ℕ) (Z : Counts × Bits → ℝ) (f g : Film) (S : Set ℤ) :
    let X := refreshChild a l v f g
    let V := fun e => stripAverage W L (Z ∘ readChild a l v e)
    (∀ e, Measurable (V e)) →
    rowMean μ S (V X) (tape (windFilm v (late a X))) =
      rowMean μ S (V f) (tape g) := by
  intro X V hm
  rw [row_pull ht S (hm X), row_pull ht S (hm f)]
  exact integral_congr_ae (Eventually.of_forall fun h => translated hv a f g h S W L Z)

end StripReadback

end TetrominoDeposition.Cell
