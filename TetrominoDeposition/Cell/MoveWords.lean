/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.CountPathTarget
public import TetrominoDeposition.Cell.RouteSize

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

def letters : Finset ℤ := {-1,0,1}

def putMove (p : ℤ × List ℤ) := p.1 :: p.2

lemma putMove_injective : Injective putMove := by
  rintro ⟨a,l⟩ ⟨b,r⟩ h
  simpa [putMove] using h

def moveWords : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | k+1 => (letters ×ˢ moveWords k).image putMove

lemma moveWords_card (k : ℕ) : (moveWords k).card = 3^k := by
  induction k with
  | zero => simp [moveWords]
  | succ k ih =>
    rw [moveWords,Finset.card_image_of_injective _ putMove_injective,Finset.card_product,
      show letters.card = 3 by decide,ih,pow_succ']

lemma moveWords_cons : c :: cs ∈ moveWords (k+1) ↔ c ∈ letters ∧ cs ∈ moveWords k := by
  rw [moveWords,Finset.mem_image]
  constructor
  · rintro ⟨p,hp,he⟩
    obtain rfl : p = (c,cs) := putMove_injective he
    exact Finset.mem_product.mp hp
  · exact fun h => ⟨(c,cs),Finset.mem_product.mpr h,rfl⟩

lemma word_length (h : cs ∈ moveWords k) : cs.length = k := by
  induction k generalizing cs with
  | zero => simp [moveWords] at h; simp [h]
  | succ k ih =>
    rw [moveWords,Finset.mem_image] at h
    obtain ⟨⟨a,l⟩,h,rfl⟩ := h
    exact congrArg Nat.succ (ih (Finset.mem_product.mp h).2)

lemma route_word (h : Route n (marks b) s y w cs x q) : cs ∈ moveWords cs.length := by
  induction h with
  | stop => simp [moveWords]
  | step _ fire hit _ read _ ih =>
    exact moveWords_cons.mpr ⟨(fits_launch (cell_fit b) fire hit read).2,ih⟩

end TetrominoDeposition.Cell
