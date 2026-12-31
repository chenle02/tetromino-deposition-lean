/-
Le Chen. Reading shared parent paths and transforming the input. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.QueryWord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

variable {stay : Bool} {R : Bits} {h : Profile ℝ} {T : Time} {g : Mark}

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
  {H : Ω → Profile ℝ} {F : Ω → Parents} {W : Ω → Set Time}

lemma query_subset {top : Bool} (ht : t ≤ T) : queryTimes top r t ⊆ Iic T := by
  cases top
  · exact fun _ hu => hu.2.le.trans ht
  · exact fun _ hu => hu.2.trans ht

lemma readOffsets_eq (top : Bool) (hn : good n) (hc : Legal b C) (ht : t ≤ T)
    (r : Time) (y : ℤ) :
    readOffsets T top (n,C,r,t,y) = (selected n C (queryTimes top r t) y).1 := by
  have hw := query_subset (top:=top) (r:=r) ht
  have eq (l : List ℤ) : indexedPath n C T (queryTimes top r t) y l ↔
      l = (selected n C (queryTimes top r t) y).1 :=
    (indexed_iff hn.1 hw).trans (follows_iff hn hc ⟨T,fun _ h => hw h⟩)
  exact pick_eq id [] ⟨(eq _).mpr rfl,fun l h => (eq l).mp h⟩

theorem parentReaders : ParentReaders := by
  constructor
  · intro s T stay
    exact ⟨readChoices s T stay,readChoices_meas s T stay,
      fun _ hn b h R => readChoices_eq hn b s T h stay R⟩
  · intro T top
    exact ⟨readOffsets T top,readOffsets_fiber T top,
      fun _ hn _ _ hc r _ ht y => readOffsets_eq top hn hc ht r y⟩

end TetrominoDeposition.Cell
