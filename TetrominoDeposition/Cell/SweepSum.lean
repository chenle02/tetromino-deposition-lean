/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.PriceSweep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {T : Time} {u b c d r x K L J C : ℝ} {m n j : ℕ} {y : ℤ}

lemma sum_steps (F : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hs : ∀ j, 1 ≤ j → j < n → r ≤ F (j+1) - F j) :
    ((n:ℝ)-1)*r ≤ F n - F 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := ih fun j hj hjn => hs j hj (by omega)
    rw [Nat.cast_succ]
    linarith [hs n hn (by omega)]

lemma sum_price_gains (h : MarkedClocks α P N B) {G : Set Ω} (hG : P.real Gᶜ ≤ 1/8)
    (hm : ∀ j : ℕ, 1 ≤ j → j < n → P.real {ω | ¬sameInput (N ω) (B ω) T j u} ≤ 1/4)
    (hn : 1 ≤ n) (hr : 0 ≤ r) (hp : strictPays P N B G T u r) :
    let J := siteSpread P N B T u n
    ((n:ℝ)-1)*(r/4) ≤ 35*(1+J)*J := by
  intro J
  refine le_trans (sum_steps (sweep P N B T u J) n hn ?_) (sweep_upper h T u n)
  intro j hj hjn
  exact sweep_step h hG (hm j hj hjn) (spread_mono h T u hj hjn.le) hj hr hp

lemma spread_from_price {t : ℝ} (ht : 0 < t) (hh :
    ((n:ℝ)-1)*(c/t/4) ≤ 35*(1+J)*J) :
    (c/140)*((n:ℝ)-1) ≤ J*(1+J)*t := by
  have he := mul_le_mul_of_nonneg_right hh ht.le
  rw [mul_assoc _ (c/t/4),div_right_comm,div_mul_cancel₀ _ ht.ne'] at he
  linarith

end Competition

end TetrominoDeposition.Cell
