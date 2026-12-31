/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.SliceTimes
public import TetrominoDeposition.Cell.TrackingCostClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r : ℝ}

open scoped Classical

def centreTest (v : ℝ → ℝ) (a l X h : ℝ) :=
  let J := nearSlopes v a l X h
  (sInf J+sSup J)/2

def testRadius (v : ℝ → ℝ) (a l X h : ℝ) :=
  let J := nearSlopes v a l X h
  (sSup J-sInf J)/4

def pieceTilts (v : ℝ → ℝ) (a l X h w : ℝ) : Finset ℝ :=
  let m := centreTest v a l X h
  let r := testRadius v a l X h
  {m,m-r,m+r,w}

lemma test_count (v : ℝ → ℝ) (a l X h w : ℝ) :
    (pieceTilts v a l X h w).card ≤ 4 := by
  unfold pieceTilts
  dsimp only
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) _)) _)

lemma test_location (hv : ConvexOn ℝ univ v) (ha : 0 < a)
    (hl : 0 < (l:ℝ)) (hh : 0 < h)
    (hp : p ∈ pieceTilts v a l X h w) :
    p = w ∨ p ∈ middleBand v a l X h := by
  have hd := level_length hv ha hl hh X
  simp only [pieceTilts,Finset.mem_insert,Finset.mem_singleton,centreTest,testRadius] at hp
  unfold middleBand
  dsimp only at hd ⊢
  rcases hp with rfl|rfl|rfl|rfl
  · right; constructor <;> linarith
  · right; constructor <;> linarith
  · right; constructor <;> linarith
  · left; rfl

end Chord

end TetrominoDeposition.Cell
