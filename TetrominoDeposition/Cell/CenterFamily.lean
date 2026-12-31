/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SlidePair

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
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable (hc : MarkedClocks α ρ frames flags)

def slot (l : Time) (k : ℕ) := (k:Time)*l

def slotTail (l : Time) (n k : ℕ) := ((n-(k+1):ℕ):Time)*l

def slotChild (hc : MarkedClocks α ρ frames flags)
    (t l : Time) (B : ℝ) (n k : ℕ) (X : FilmL ρ) :=
  centeredChild hc t (slot l k) l (slotTail l n k) B X

lemma center_before (hk : k < j) (t l : Time) (B : ℝ) (n : ℕ) (X : FilmL ρ) :
    projectPiece hc (t+slot l k) l (slotChild hc t l B n j X) =
      slotChild hc t l B n j X := by
  have he := keep_before hc t (slot l j) l (slotTail l n j) (slotChild hc t l B n j X)
  unfold slotChild at he ⊢
  rw [keep_centered] at he
  refine fixed_enclosed hc le_self_add ?_ he
  have h : ((k+1:ℕ):Time)*l ≤ (j:Time)*l :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) zero_le
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at h
  rw [add_assoc]
  exact add_le_add_right h t

lemma center_ordered (hk : k < j) (t l : Time) (B : ℝ) (n : ℕ) (X : FilmL ρ) :
    inner ℝ (slotChild hc t l B n k X) (slotChild hc t l B n j X) = 0 := by
  rw [← center_before hc hk t l B n X,← proj_symmetric,slotChild,centered_zero,
    inner_zero_left]

lemma center_orthogonal (hk : k ≠ j) (t l : Time) (B : ℝ) (n : ℕ) (X : FilmL ρ) :
    inner ℝ (slotChild hc t l B n k X) (slotChild hc t l B n j X) = 0 := by
  rcases lt_or_gt_of_ne hk with ht|ht
  · exact center_ordered hc ht _ _ _ _ _
  rw [real_inner_comm]
  exact center_ordered hc ht _ _ _ _ _

end Chord

end TetrominoDeposition.Cell
