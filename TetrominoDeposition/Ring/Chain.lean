/-
Le Chen. Finite chain lengths in the two scanning orders. Book, Chapters 4 and 6.
-/
module

public import TetrominoDeposition.Ring.SearchTarget
public import TetrominoDeposition.Cell.Extent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {J C : Finset ℤ} {w u : List (ZMod L)}
  {x y z : ZMod L} {i k : ℕ}

lemma Chain.empty (J C : Finset ℤ) (w : List (ZMod L)) (x : ZMod L) :
    Chain J C w x x 0 := by
  induction w with
  | nil => exact .nil _
  | cons a _ ih => exact .skip a ih

lemma Chain.length (h : Chain J C w x y k) : k ≤ w.length := by
  induction h with
  | nil => exact le_rfl
  | skip _ _ ih => exact Nat.le_succ_of_le ih
  | take _ _ _ ih => exact Nat.succ_le_succ ih

lemma Chain.drop (h : Chain J C w x y (k+1)) : ∃ z, Chain J C w x z k := by
  induction w generalizing x k with
  | nil => cases h
  | cons a w ih =>
    cases h with
    | skip _ h =>
      obtain ⟨z,hz⟩ := ih h
      exact ⟨z,.skip a hz⟩
    | take hb hc h =>
      cases k with
      | zero => exact ⟨_,.empty _ _ _ _⟩
      | succ k =>
        obtain ⟨z,hz⟩ := ih h
        exact ⟨z,.take hb hc hz⟩

lemma Chain.append (h : Chain J C w x y i) (g : Chain J C u y z k) :
    Chain J C (w ++ u) x z (i+k) := by
  induction h with
  | nil => simpa using g
  | skip a _ ih => exact .skip a (ih g)
  | take hb hc _ ih =>
    rw [Nat.succ_add]
    exact .take hb hc (ih g)

lemma Chain.reverse (h : Chain J C w x y k) : Chain C J w.reverse y x k := by
  induction h with
  | nil => exact .nil _
  | skip a _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.skip _ (.nil _))
  | take hb hc _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.take hc hb (.nil _))

lemma seek_zero (s : Cell.EndFixed) (w : List (ZMod L)) (x : ZMod L) :
    seek s w x 0 := by
  cases s <;> exact ⟨x,.empty _ _ _ _⟩

lemma seek_length {s : Cell.EndFixed} (h : seek s w x k) : k ≤ w.length := by
  obtain ⟨y,hy⟩ := h
  cases s with
  | output =>
    change Chain _ _ w.reverse x y k at hy
    simpa using hy.length
  | input => exact Chain.length hy

lemma seek_iff (s : Cell.EndFixed) (w : List (ZMod L)) (x : ZMod L) (k : ℕ) :
    seek s w x k ↔ k ≤ depth s w x := by
  apply Cell.extent_spec (seek_zero s w x)
  · rintro i ⟨y,hy⟩
    cases s <;> exact Chain.drop hy
  · exact ⟨w.length, fun h => (Nat.not_succ_le_self _) (seek_length h)⟩

lemma depth_le (s : Cell.EndFixed) (w : List (ZMod L)) (x : ZMod L) :
    depth s w x ≤ w.length := seek_length ((seek_iff s w x _).mpr le_rfl)

lemma offset_distance (b : ℤ) (hb : b ∈ Cell.outputs) (c : ℤ) (hc : c ∈ Cell.inputs) :
    |c-b| ≤ 4 := by
  obtain ⟨_,_⟩ := Finset.mem_Icc.mp hb
  obtain ⟨_,_⟩ := Finset.mem_Icc.mp hc
  rw [abs_le]
  omega

end TetrominoDeposition.Ring
