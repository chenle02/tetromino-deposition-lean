/-
Le Chen. The expected gain from increasing the separation by one. Book, Chapters 13 and 14.
As credited in Chapter 13, the idea of competing sources came from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.BoxComparison
public import TetrominoDeposition.Cell.PriceMaximum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology

variable {n : Counts} {Y : Pair} {h : Profile ℝ} {p : Race}
  {i j y d : ℤ} {u a b r : ℝ} {t : Time} {B : Bits} {J : List Key}
  {Λ Γ : Finset ℤ} {w W : List Letter}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
lemma dominates_box (hy : 1 ≤ y) (u b : ℝ) (d : ℤ) (L : ℕ) (w : List Launch) :
    Dominates (w.foldl (boxSend d L) (runPair y u b)) := by
  apply dominates_of_aligned
  exact align_box (p:=runPair y u b) d L (aligned_start y hy _) w

lemma gain_nonneg (hy : 1 ≤ y) (u b : ℝ) (d : ℤ) (L : ℕ) (w : List Launch) :
    0 ≤ gain y u b d L w := by
  let p := runPair y u b
  let r := w.foldl (boxSend d L) p
  have h : IsGreatest (range (account u 0 r.original)) (priced y u b (keepOrdinary w) : Value) := by
    dsimp only [r]
    rw [original_word]
    exact price_account y u b 0 (b-u*y) _ (add_zero _).symm
  have h' : IsGreatest (range (account u u r.enlarged))
      (priced (y+1) u b (moved d L p w) : Value) := by
    dsimp only [r]
    rw [enlarged_word]
    exact price_account (y+1) u b u (b-u*y) _ (by push_cast; ring)
  obtain ⟨j,hj⟩ := h.1
  apply sub_nonneg.mpr
  apply WithBot.coe_le_coe.mp
  exact hj.ge.trans ((account_dom (dominates_box hy u b d L w) u j).trans
    (h'.2 ⟨_,rfl⟩))

end Competition

end TetrominoDeposition.Cell
