/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.TaggedLaunches
public import TetrominoDeposition.Cell.VacantIndex

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {U W X A D V : List (Label L)} {p : ℤ → Bool} {J : GapTag}
  {y : ℤ} {u b : ℝ} {m : ℕ}

def lastLabel (L : ℕ) [NeZero L] : ZMod L := ↑(L-1 : ℕ)

lemma last_val (L : ℕ) [NeZero L] : (lastLabel L).val = L-1 :=
  ZMod.val_natCast_of_lt (Nat.sub_lt (NeZero.pos _) Nat.one_pos)

lemma is_ordinary (i : ZMod L) : i.val + 1 < L ↔ i ≠ lastLabel L := by
  have hi := i.val_lt
  rw [Ne,← (ZMod.val_injective L).eq_iff,last_val]
  omega

def mask (d : ℤ) (p : ℤ → Bool) (i : ZMod L) : Bool :=
  if i.val + 1 < L then p (d+i.val) else true

lemma mask_last (d : ℤ) (p : ℤ → Bool) : mask d p (lastLabel L) = true := by
  simp [mask,is_ordinary]

lemma last_decode (d : ℤ) (e : Bool) : decode d (lastLabel L,e) = (none,e) := by
  simp [decode,is_ordinary]

lemma decode_cancel (e : U.map (decode d) = W.map (decode d)) : U = W :=
  (List.map_inj_right (f:=decode (L:=L) d) fun _ _ h => decode_inj d h).mp e

lemma inside_decode (X : List (Label L)) (d : ℤ) (p : ℤ → Bool) :
    (withinPart (mask d p) X).map (decode d) = takePart p (X.map (decode d)) := by
  induction X with
  | nil => rfl
  | cons z X ih =>
    rcases z with ⟨i,e⟩
    by_cases h : i.val + 1 < L
    · cases he : p (d + i.cast) <;>
        simp [withinPart,takePart,decode,mask,retains,h,he] at ih ⊢ <;> exact ih
    · simp [List.filter_cons,withinPart,takePart,decode,mask,retains,h] at ih ⊢
      exact ih

end Competition

end TetrominoDeposition.Cell
