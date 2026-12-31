/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.SpatialLogTarget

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

lemma price_room {ℓ : ℝ} (hL : 0 ≤ L) (hℓ : 1 ≤ ℓ) (h1 : c ≤ 1)
    (hn : 2 ≤ n → ∃ J : ℝ, 0 ≤ J ∧ J ≤ 2*L ∧ c*((n:ℝ)-1) ≤ J*(1+J)*ℓ^2) :
    c*((n:ℝ)+1) ≤ 6*(1+L)^2*ℓ^2 := by
  have hbase : 1 ≤ (1+L)^2*ℓ^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hℓ)
  by_cases h : 2 ≤ n
  · obtain ⟨J,hJ,hJ',he⟩ := hn h
    have ha : J*(1+J) ≤ 4*(1+L)^2 := by
      calc
        _ ≤ (2*L)*(1+2*L) := by gcongr
        _ ≤ _ := by nlinarith
    linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ℓ)]
  have hl : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
  nlinarith

lemma cutoff_fourth {ℓ t : ℝ} (hL : 0 ≤ L) (hℓ : 1 ≤ ℓ) (ht : 0 ≤ t)
    (hc : 0 < c) (h1 : c ≤ 1) (hd : 0 < d)
    (h : ∀ n : ℕ, 2 ≤ n → (n:ℝ)*(1+L)^2 ≤ d*t →
      ∃ J : ℝ, 0 ≤ J ∧ J ≤ 2*L ∧ c*((n:ℝ)-1) ≤ J*(1+J)*ℓ^2) :
    c*d*t ≤ 6*(1+L)^4*ℓ^2 := by
  let n := ⌊d*t/(1+L)^2⌋₊
  have hp : 0 < (1+L)^2 := by positivity
  have hn : (n:ℝ)*(1+L)^2 ≤ d*t :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hr := price_room hL hℓ h1 (n:=n) fun h' => h n h' hn
  have hf : d*t < ((n:ℝ)+1)*(1+L)^2 := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  linarith [mul_le_mul_of_nonneg_left hf.le hc.le,mul_le_mul_of_nonneg_right hr hp.le]

end Competition

end TetrominoDeposition.Cell
