/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.MoveWords

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

variable {w w' : Set Time} {cs : List ℤ} {q c : ℤ} {X : ClockField}

def wordValue (y : ℤ) (cs : List ℤ) : List ℤ × ℤ × ℤ :=
  (cs,y + cs.sum,cs.count 0)

lemma wordValue_injective (y : ℤ) : Injective (wordValue y) :=
  fun _ _ h => congrArg Prod.fst h

lemma route_value (h : Route n (marks b) s y w cs x q) :
    (cs,x,q) = wordValue y cs := by
  induction h with
  | stop => simp [wordValue]
  | @step y w u a g c cs x q _ hf hit _ read _ ih =>
    obtain ⟨hj,_⟩ := fits_launch (cell_fit b) hf hit read
    rw [Finset.mem_singleton] at hj
    have he := sub_eq_zero.mp hj
    have hw : weight g (y-a) c = if c = 0 then 1 else 0 := by
      rw [hj,← hf.2]
      rw [← hf.2] at read
      exact (cell_data _).2.2 c read
    simp only [wordValue,Prod.mk.injEq,true_and] at ih
    simp only [wordValue,hw,ih.1,ih.2,List.sum_cons,List.count_cons,Prod.mk.injEq,true_and]
    by_cases hc : c = 0 <;> simp [hc,he,add_assoc,add_comm]

lemma code_unique {p p' : List ℤ × ℤ × ℤ}
    (hp : p ∈ routes n (marks b) s t y) (hp' : p' ∈ routes n (marks b) s t y)
    (he : p.1 = p'.1) : p = p' := by
  have eq : p = wordValue y p.1 := route_value hp
  rw [eq,he]
  exact (route_value hp').symm

end TetrominoDeposition.Cell
