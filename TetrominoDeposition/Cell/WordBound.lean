/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.WordValue
public import TetrominoDeposition.Cell.DepthClosure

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

def shortWords : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | k+1 => insert [] ((letters ×ˢ shortWords k).image putMove)

lemma shortWords_card (k : ℕ) : (shortWords k).card ≤ 4^k := by
  induction k with
  | zero => simp [shortWords]
  | succ k ih =>
    rw [shortWords]
    apply (Finset.card_insert_le _ _).trans
    rw [Finset.card_image_of_injective _ putMove_injective,Finset.card_product,
      show letters.card = 3 by decide,pow_succ']
    have hp : 0 < (4:ℕ)^k := by positivity
    omega

lemma short_of_word (h : cs ∈ moveWords cs.length) (hk : cs.length ≤ k) :
    cs ∈ shortWords k := by
  induction k generalizing cs with
  | zero =>
    have he : cs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    simp [he,shortWords]
  | succ k ih =>
    rw [shortWords]
    cases cs with
    | nil => exact Finset.mem_insert_self _ _
    | cons c cs =>
      obtain ⟨hc,hs⟩ := moveWords_cons.mp h
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(c,cs),Finset.mem_product.mpr ⟨hc,ih hs (Nat.le_of_succ_le_succ hk)⟩,rfl⟩)

def cellSearch (n : Counts) (s t : Time) (y : ℤ) :=
  extent (seek .output n {0} {-1,0,1} s t y)

lemma short_route (hd : exactDepth n) (hst : s ≤ t) {p : List ℤ × ℤ × ℤ}
    (hp : p ∈ routes n (marks b) s t y) : p.1.length ≤ cellSearch n s t y :=
  (hd .output {0} {-1,0,1} s t hst y _).mp (route_back (cell_fit b) hp)

lemma cardinal_routes (hd : exactDepth n) (hst : s ≤ t) {F : Finset (List ℤ × ℤ × ℤ)}
    (hf : (F : Set _) ⊆ routes n (marks b) s t y) :
    F.card ≤ 4 ^ cellSearch n s t y := by
  have hs : F ⊆ (shortWords (cellSearch n s t y)).image (wordValue y) := by
    intro p hp
    exact Finset.mem_image.mpr ⟨p.1,short_of_word (route_word (hf hp))
      (short_route hd hst (hf hp)),(route_value (hf hp)).symm⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (shortWords_card _))

end TetrominoDeposition.Cell
