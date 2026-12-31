/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ChildCountTarget
public import TetrominoDeposition.Cell.MedianRampsClosure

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

lemma attach_origin (f g : Film) : attachFilm 0 f g = g := by
  apply Subtype.ext
  apply Prod.ext
  · funext i x
    simp [attachFilm,prependRecord,tape,(f.property.1 i).1]
  funext p
  simp [attachFilm,prependRecord,tape,(f.property.1 p.1).1]

lemma capped_time (t s u : Time) : min u (t+s)-t = min (u-t) s := by
  rcases le_total u (t+s) with he|he
  · rw [min_eq_left he,min_eq_left ((tsub_le_iff_right).mpr
      (by rw [add_comm];exact he))]
  rw [min_eq_right he,add_tsub_cancel_left,min_eq_right]
  exact le_tsub_of_add_le_right ((add_comm s t).trans_le he)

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

end Chord

end TetrominoDeposition.Cell
