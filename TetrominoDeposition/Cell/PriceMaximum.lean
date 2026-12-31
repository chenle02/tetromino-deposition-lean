/-
Le Chen. The expected gain from increasing the separation by one. Book, Chapters 13 and 14.
As credited in Chapter 13, the idea of competing sources came from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.PairOffers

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
def account (u r : ℝ) (Y : Pair) (j : ℤ) :=
  max (Y.left j + ((u*j : ℝ) : Value)) (Y.right j + ((u*j-r : ℝ) : Value))

lemma price_account (y : ℤ) (u b r a : ℝ) (w : List Letter) (ha : a = b-u*y+r) :
    IsGreatest (range (account u r (applyPair (start y a) w))) (priced y u b w : Value) := by
  let h := fun j : ℤ => u*(j:ℝ)
  have l := wordDuality.1 w 0 0 h
  have s := eval_sub (wordDuality.1 w y a h) r
  rw [zero_add] at l
  rw [show a + w.foldr readRow h y - r = w.foldr readRow h y - u*y + b by rw [ha]; ring] at s
  rw [pair_entries]
  exact eval_join l s

lemma account_dom (g : Dominates p) (u : ℝ) (j : ℤ) :
    account u 0 p.original j ≤ account u u p.enlarged (imageSite p.cut j) := by
  apply le_trans _ (g.2.2.2 u j)
  rw [account,sub_zero]
  exact max_le (add_le_add (le_max_left _ _) le_rfl)
    (add_le_add (le_max_right _ _) le_rfl)

end Competition

end TetrominoDeposition.Cell
