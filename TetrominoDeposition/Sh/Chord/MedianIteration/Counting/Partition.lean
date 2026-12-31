/-
Le Chen. P:sh-chord A4a. Partition for marked anchor records. Book, Chapters 14 and 20.
Adapted from Cell/FilmOffsets, StitchChain, NestedTape, SeparatedPieces.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.RampsTarget
public import TetrominoDeposition.Sh.MarkReplace.Speed
public import TetrominoDeposition.Sh.MarkReplace.Refresh
public import TetrominoDeposition.Cell.PastRead
public import TetrominoDeposition.Cell.InsertParent

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (prependRecord renewPiece capped_time)

namespace MarkReplace.Counting

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {μ : Measure Mark}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

section StitchChain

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

lemma attach_origin (f g : Film) : attachFilm 0 f g = g := by
  apply Subtype.ext
  apply Prod.ext
  · funext i x
    simp [attachFilm,prependRecord,tape,(f.property i).1]
  funext p
  simp [attachFilm,prependRecord,tape,(f.property p.1).1]

lemma attach_chain (t s : Time) (f g v : Film) :
    attachFilm (t+s) (attachFilm t f g) v = attachFilm t f (attachFilm s g v) := by
  have ht : t ≤ t+s := le_self_add
  apply Subtype.ext
  apply Prod.ext
  · funext i u
    simp only [attachFilm,prependRecord,tape,min_assoc,min_eq_right ht,capped_time,
      tsub_add_eq_tsub_tsub,add_assoc]
  funext p
  simp only [attachFilm,prependRecord,tape,min_eq_right ht,add_tsub_cancel_left]
  by_cases h : p.2 < f.val.1 p.1 t
  · simp only [ite_eq_left (show p.2 < f.val.1 p.1 t + g.val.1 p.1 s by omega),
      ite_eq_left h]
  simp only [ite_eq_right h,Nat.sub_sub]
  split_ifs <;> first | rfl | omega

end StitchChain

section NestedTape

lemma attach_refine (t s : Time) (f g : Film) :
    attachFilm (t+s) f g = attachFilm t f (attachFilm s (late t f) g) := by
  rw [← attach_chain,attach_late]

lemma renew_tape (t s : Time) (f g : Film) :
    tape (refresh t s f g) = renewPiece t s (tape f) (tape g) := rfl

lemma refresh_zero (t : Time) (f g : Film) : refresh t 0 f g = f := by
  rw [refresh,attach_origin,add_zero,attach_late]

lemma refresh_refine (t s d : Time) (f g : Film) :
    refresh (t+s) d f g = attachFilm t f (refresh s d (late t f) g) := by
  rw [refresh,attach_refine,refresh,late_add,add_assoc]

lemma refresh_splice (t s : Time) (f g v : Film) :
    refresh t s (attachFilm (t+s) f g) v = attachFilm t f (attachFilm s v g) := by
  rw [refresh,late_attach,attach_refine,← attach_early t (attachFilm t f _),
    early_attach,attach_early]

lemma refresh_overwrite (t s : Time) (f g v : Film) :
    refresh t s (refresh t s f g) v = refresh t s f v := by
  rw [refresh,refresh_late,← attach_early t (refresh _ _ _ _),
    refresh_early,attach_early]
  rfl

end NestedTape

section SeparatedPieces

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

end SeparatedPieces

end MarkReplace.Counting

end TetrominoDeposition.Sh.Link
