/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.NestedTape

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
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

lemma refresh_inside (t s h d : Time) (f g v : Film) :
    refresh (t+s+h) d (refresh t s f g) v =
      attachFilm t f (attachFilm s g (refresh h d (late (t+s) f) v)) := by
  rw [refresh_refine (t+s),refresh_late,refresh,attach_chain,← attach_early s
    (attachFilm s _ _),early_attach,attach_early]

lemma refresh_follow (t s d : Time) (f g v : Film) :
    refresh (t+s) d (refresh t s f g) v =
      refresh t (s+d) f (attachFilm s g v) := by
  have h := refresh_inside t s 0 d f g v
  rw [add_zero] at h
  rw [h,refresh,attach_origin,zero_add,late_add,refresh,attach_chain,add_assoc]

lemma refresh_commute (ht : t+s ≤ u) (d : Time) (f g v : Film) :
    refresh u d (refresh t s f g) v = refresh t s (refresh u d f v) g := by
  obtain ⟨h,rfl⟩ := exists_add_of_le ht
  rw [refresh_inside,refresh_refine (t+s),refresh_splice]

lemma refresh_keep (t h l d : Time) (f g v : Film) :
    refresh t (h+l+d) f (refresh h l (attachFilm (h+l) g v) (late (t+h) f)) =
      refresh (t+h+l) d (refresh t h f g) v := by
  rw [refresh_splice,refresh_inside]
  rw [refresh,← attach_chain h l,attach_chain (h+l) d,attach_chain h l,
    refresh,late_add,add_assoc t h (l+d),add_assoc h l d]

end Chord

end TetrominoDeposition.Cell
