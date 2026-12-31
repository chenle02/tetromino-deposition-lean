/-
Le Chen. The word of letters of a field in a box, and the marked word of a larger field: all
its letters, those of the smaller field unmarked. Book, Chapter 15 (the old launches and the
added launches).
-/
module

public import TetrominoDeposition.Cell.IncrementSuffix
public import TetrominoDeposition.Cell.PowerRateWord

@[expose] public section
noncomputable section

open Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {T : Time} {x x' : ClockField}
variable (d : ℤ) (L : ℕ)

/-- The letters of the box up to the horizon, latest first. -/
def wordAt (T : Time) (x : ClockField) : List Letter := (keysTimed d L x T).map Prod.fst

lemma wordAt_meas (T : Time) : @Measurable _ _ _ ⊤ (wordAt d L T) := by
  let _ : MeasurableSpace (List (Key × Bool × Bool × Bool)) := ⊤
  let _ : MeasurableSpace (List Letter) := ⊤
  have h : wordAt d L T =
      (fun l : List (Key × Bool × Bool × Bool) => l.map fun q => ((q.1.1, q.2.1) : Letter)) ∘
        launchData d L T ∘ fun x => (x, 0) := by
    funext x
    simp only [wordAt, keysTimed, launchData, comp_apply, List.map_map]
    rfl
  rw [h]
  exact measurable_from_top.comp ((launchData_meas d L T).comp measurable_prodMk_right)

/-- For the field of marked clocks it is the word of the schedule. -/
lemma wordAt_field (hn : regular n) (B : Bits) (T : Time) :
    wordAt d L T (fieldOf n B) = letters B (boxSched d L n 0 T) := by
  rw [wordAt, timed_same (keys_timed d L (clean_field hn B) T)
    (boxTimed_spec d L hn B 0 T) fun _ _ _ => Iff.rfl]
  simp only [boxTimed, letters, List.map_map]
  rfl

open scoped Classical in
/-- The letters of x' in the box with the launches that x does not have
marked. -/
def marked (T : Time) (x x' : ClockField) : List (Letter × Bool) :=
  (keysTimed d L x' T).map fun q => (q.1, decide (¬ ring (fun j => x (j, q.1.2)) q.1.1 q.2))

lemma marked_all (T : Time) (x x' : ClockField) :
    allOf (marked d L T x x') = wordAt d L T x' := by
  simp only [allOf, marked, wordAt, List.map_map]
  rfl

open scoped Classical in
/-- The launches of x' that x has are the launches of x. -/
lemma keys_filter (h : Clean x) (h' : Clean x') (T : Time)
    (hr : ∀ i e v, ring (fun j => x (j, e)) i v → ring (fun j => x' (j, e)) i v) :
    ((keysTimed d L x' T).filter fun q => decide (ring (fun j => x (j, q.1.2)) q.1.1 q.2)) =
      keysTimed d L x T := by
  have g' := keys_timed d L h' T
  have gf : TimedList (Finset.Ico d (d + L)) x (Ioc 0 T) ((keysTimed d L x' T).filter fun q =>
      decide (ring (fun j => x (j, q.1.2)) q.1.1 q.2)) := by
    refine ⟨g'.1.sublist List.filter_sublist, fun q => ?_⟩
    rw [List.mem_filter, g'.2, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b, -⟩, c⟩
      exact ⟨a, b, c⟩
    · rintro ⟨a, b, c⟩
      exact ⟨⟨a, b, hr _ _ _ c⟩, c⟩
  exact timed_same gf (keys_timed d L h T) fun _ _ _ => Iff.rfl

/-- The unmarked letters are the word of x. -/
lemma marked_kept (h : Clean x) (h' : Clean x') (T : Time)
    (hr : ∀ i e v, ring (fun j => x (j, e)) i v → ring (fun j => x' (j, e)) i v) :
    keptOf (marked d L T x x') = wordAt d L T x := by
  classical
  rw [wordAt, ← keys_filter d L h h' T hr, keptOf, marked, List.filter_map, List.map_map]
  congr 1
  refine List.filter_congr fun q _ => ?_
  simp

end Competition

end TetrominoDeposition.Cell
