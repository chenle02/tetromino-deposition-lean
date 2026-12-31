/-
Le Chen. P:sh-chord B2. Read marked windows at sites selected by later records. Adapted from
Cell/Edge/JoinChain and Cell/FilmOffsets. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Rows
public import TetrominoDeposition.Cell.Edge.JoinMoments

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace
open Edge (meas_dep meas_dep_set mp_integral mp_lintegral slice_bound)

/-! ### Film identities -/

section Film

lemma early_val1 (L : Time) (f : Film) (i : ℤ) (t : Time) :
    (early L f).val.1 i t = f.val.1 i (min t L) := rfl

lemma early_val2 (L : Time) (f : Film) (q : ℤ × ℕ) :
    (early L f).val.2 q = if q.2 < f.val.1 q.1 L then f.val.2 q else (19, false) := rfl

lemma excerpt_val1 (a s : Time) (f : Film) (i : ℤ) (u : Time) :
    (excerpt a s f).val.1 i u = f.val.1 i (a + min u s) - f.val.1 i a := rfl

lemma excerpt_val2 (a s : Time) (f : Film) (q : ℤ × ℕ) :
    (excerpt a s f).val.2 q = if q.2 < f.val.1 q.1 (a + s) - f.val.1 q.1 a then
      f.val.2 (q.1, f.val.1 q.1 a + q.2) else (19, false) := rfl

/-- An excerpt inside [0, L] reads only the film up to time L. -/
lemma excerpt_early {a s L : Time} (h : a + s ≤ L) (f : Film) :
    excerpt a s (early L f) = excerpt a s f := by
  have ha : a ≤ L := le_trans le_self_add h
  apply Subtype.ext
  apply Prod.ext
  · funext i u
    have h1 : a + min u s ≤ L := le_trans (add_le_add le_rfl (min_le_right u s)) h
    change (excerpt a s (early L f)).val.1 i u = (excerpt a s f).val.1 i u
    rw [excerpt_val1, excerpt_val1, early_val1, early_val1, min_eq_left h1, min_eq_left ha]
  · funext p
    have hm : f.val.1 p.1 (a + s) ≤ f.val.1 p.1 L := (f.property p.1).2.1 h
    have hm2 : f.val.1 p.1 a ≤ f.val.1 p.1 (a + s) := (f.property p.1).2.1 le_self_add
    change (excerpt a s (early L f)).val.2 p = (excerpt a s f).val.2 p
    rw [excerpt_val2, excerpt_val2, early_val2, early_val1, early_val1, min_eq_left h,
      min_eq_left ha]
    by_cases h1 : p.2 < f.val.1 p.1 (a + s) - f.val.1 p.1 a
    · have h2 : f.val.1 p.1 a + p.2 < f.val.1 p.1 L := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_left_of_eq_true _ _ (eq_true h2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1)]

lemma roll_late (t : Time) (k : ℤ) (f : Film) : roll k (late t f) = late t (roll k f) := by
  apply Subtype.ext
  rfl

lemma excerpt_roll (a s : Time) (k : ℤ) (f : Film) :
    excerpt a s (roll k f) = roll k (excerpt a s f) := by
  rw [excerpt, excerpt, ← roll_late, roll_early]

lemma excerpt_late (a b s : Time) (f : Film) : excerpt b s (late a f) = excerpt (a + b) s f := by
  rw [excerpt, excerpt, late_add]

lemma roll_sum (k z : ℤ) (f : Film) : roll z (roll k f) = roll (z+k) f := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    simp only [roll,shift]
    rw [show i + -z + -k = i + -(z+k) by omega]
  funext p
  simp only [roll,shiftMarks]
  rw [show p.1 + -z + -k = p.1 + -(z+k) by omega]

lemma roll_zero (f : Film) : roll 0 f = f := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    simp [roll,shift]
  funext p
  simp [roll,shiftMarks]

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- The window over [0, L], rolled by an integer read from the film after L, is a fresh
copy of the window, independent of that later film (fresh clocks and translation). -/
theorem skew_mp (hc : Inputs μ ρ frames labels) (L : Time) {K : Film → ℤ}
    (hK : Measurable K) :
    MeasurePreserving (fun g => (late L g, roll (K (late L g)) (early L g)))
      ρ (ρ.prod (pastLaw ρ L)) := by
  have h1 := (Measure.measurePreserving_swap (μ := pastLaw ρ L) (ν := ρ)).comp (split_film hc L)
  have h2 : MeasurePreserving (fun p : Film × Film => (p.1, roll (K p.1) p.2))
      (ρ.prod (pastLaw ρ L)) (ρ.prod (pastLaw ρ L)) :=
    MeasurePreserving.skew_product (MeasurePreserving.id ρ)
      (meas_dep (hK.comp measurable_fst) fun k => (roll_meas k).comp measurable_snd)
      (Filter.Eventually.of_forall fun G => (roll_past hc L (K G)).map_eq)
  exact h2.comp h1

end Film

lemma probe_film_meas (w : Window) (x y q : ℤ) :
    MeasurableSet {f : Film | probe w x y q (tape f)} :=
  tape_meas (probe_meas _ _ _ _)

end TetrominoDeposition.Sh.ChordEdge.Joining
