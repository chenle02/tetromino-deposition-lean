/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ResampleEstimate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma move_times (hA : 2 ≤ A) (hU : X/R ≤ (u:ℝ))
    (ht : (u:ℝ)*A^2000 ≤ X) (hd : (d:ℝ) = (u:ℝ)*A^800) :
    (u:ℝ) ∈ Icc (X/R) (2*X) ∧ (d:ℝ) ∈ Icc (X/R) (2*X) ∧
      ((d+d:Time):ℝ) ∈ Icc (X/R) X := by
  have ha : 1 ≤ A := by linarith
  have h₁ : (u:ℝ) ≤ d := by
    rw [hd]
    exact le_mul_of_one_le_right u.coe_nonneg (one_le_pow₀ ha)
  have h₂ : 2*A^800 ≤ A^2000 := by
    calc
      _ ≤ A*A^800 := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = A^801 := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ ha (by decide)
  have h₃ : (d:ℝ)+d ≤ X := by
    rw [hd]
    linarith only [ht,mul_le_mul_of_nonneg_left h₂ u.coe_nonneg]
  rw [NNReal.coe_add]
  exact ⟨⟨hU,by linarith [u.coe_nonneg]⟩,⟨hU.trans h₁,by linarith [u.coe_nonneg]⟩,
    hU.trans (h₁.trans (le_add_of_nonneg_right d.coe_nonneg)),h₃⟩

lemma translate_cost_bound (hc : 1 ≤ C) (ha : 1 ≤ A) (hh : 0 < h) (h' : L ≤ 2*h) :
    2*(h+54*(A*h))+C*A*L ≤ (2*C+110)*A*h := by
  have hA := zero_lt_one.trans_le ha
  have hC := zero_lt_one.trans_le hc
  linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ C*A by positivity),
    le_mul_of_one_le_left hh.le ha]

end Chord

end TetrominoDeposition.Cell
