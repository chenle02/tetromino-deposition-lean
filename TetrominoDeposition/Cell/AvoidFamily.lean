/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidIndexMeas
public import TetrominoDeposition.Cell.AvoidRoute
public import TetrominoDeposition.Cell.AvoidExterior

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {F : ℤ → Set Time} {n : Counts} {b : Bits} {T s t r : Time}
  {y c : ℤ} {top : Bool} {l : List ℤ} {u : ℝ} {X Y : Counts × Bits}

def avoidFamily (T : Time) (F : ℤ → Set Time) (x : Counts × Bits) : Set (List ℤ) :=
  {l | avoidIndex F x.1 x.2 T true T 0 l}

lemma avoid_family_iff (hn : good n) :
    l ∈ avoidFamily T F (n,b) ↔ avoids F n b true T 0 l :=
  avoid_index_iff hn.1 le_rfl

lemma avoid_family_meas (T : Time) (hf : ∀ z, OrdConnected (F z)) (l : List ℤ) :
    MeasurableSet {x | l ∈ avoidFamily T F x} :=
  avoid_index_meas hf T measurable_const true 0 l

lemma avoid_family_route (hn : good n) (h : l ∈ avoidFamily T F (n,b)) :
    wordValue 0 l ∈ routes n (marks b) 0 T 0 :=
  avoiding_value ((avoid_family_iff hn).mp h)

lemma avoid_family_finite (hn : good n) (b : Bits) (T : Time) (F : ℤ → Set Time) :
    (avoidFamily T F (n,b)).Finite := by
  have h := (path_formula hn (marks b) 0 T bot_le 0).1
  exact (h.preimage (wordValue_injective 0).injOn).subset
    (fun _ hl => avoid_family_route hn hl)

lemma avoid_family_same (hx : good X.1) (hy : good Y.1) (he : sameExterior T F X Y) :
    avoidFamily T F X = avoidFamily T F Y := by
  ext l
  rw [show l ∈ avoidFamily T F X ↔ _ from avoid_family_iff hx,
      show l ∈ avoidFamily T F Y ↔ _ from avoid_family_iff hy]
  exact ⟨exterior_avoid he le_rfl,exterior_avoid he.symm le_rfl⟩

end Chord

end TetrominoDeposition.Cell
