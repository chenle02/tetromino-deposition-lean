/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.GridTotals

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
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j : ℕ} {f : Finset ℝ} {X₀ K : ℝ}
  {sites gains : ℕ → ℤ} {rad err : ℕ → ℝ} {U₀ : ℕ → Set ℝ}

/-- A linear dependence on distance suffices because R is large.
The deterministic tests use this allowance at every distance. -/
def spatialAllowance (B h R D Z : ℝ) := B*h*(1+Z/(R^8*D))

lemma allowance_ge (hB : 1 ≤ B) (hh : 0 < h) (hr : 1 ≤ R)
    (hd : 0 < D) (hz : 0 ≤ Z) : B*h ≤ spatialAllowance B h R D Z := by
  have hr' := zero_lt_one.trans_le hr
  have hb := zero_lt_one.trans_le hB
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

lemma allowance_le (hB : 1 ≤ B) (hh : 0 < h) (hr : 1 ≤ R)
    (hd : 0 < D) (hz : Z ≤ R^4*D) : spatialAllowance B h R D Z ≤ 2*B*h := by
  have hr' := zero_lt_one.trans_le hr
  have hb := zero_lt_one.trans_le hB
  have h₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hr (by decide : (4:ℕ) ≤ 8)) hd.le
  have h₂ := (div_le_one (by positivity : 0 < R^8*D)).mpr (hz.trans h₁)
  unfold spatialAllowance
  linarith only [mul_le_mul_of_nonneg_left h₂ (mul_pos hb hh).le]

lemma absorb_distance (hB : 1 ≤ B) (hr : 1000*B ≤ R)
    (hd : 0 < D) (hz : 0 ≤ Z) (hu : Z ≤ 32*R*B*D*(1+Z/(R^8*D))) : Z ≤ R^4*D := by
  have hr₀ : 1 ≤ R := by linarith
  have hr' := zero_lt_one.trans_le hr₀
  have h₁ : 64*R*B ≤ R^4 := by
    have h₂ := pow_le_pow_right₀ hr₀ (by decide : (2:ℕ) ≤ 4)
    linarith only [h₂,mul_le_mul_of_nonneg_left hr hr'.le,mul_pos hr' (zero_lt_one.trans_le hB)]
  have h₂ := mul_le_mul_of_nonneg_right h₁ hd.le
  have h₃ := mul_le_mul_of_nonneg_right
    (h₁.trans (pow_le_pow_right₀ hr₀ (by decide : (4:ℕ) ≤ 8))) hd.le
  have h₄ := mul_le_mul_of_nonneg_right h₃ (div_nonneg hz (by positivity : 0 ≤ R^8*D))
  rw [mul_div_cancel₀ _ (by positivity : R^8*D ≠ 0)] at h₄
  linarith only [hu,h₂,h₄]

end Chord

end TetrominoDeposition.Cell
