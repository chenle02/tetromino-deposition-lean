/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.SpatialAllowance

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

lemma absorb_radii (hB : 1 ≤ B) (hr : 1000*B ≤ R) (hj : (j:ℝ) ≤ 2*R)
    (hD : 0 < D) (hW : 1 ≤ X₀) (hW' : X₀ ≤ 2*D) (hh : 0 < h)
    (hz : 0 ≤ Z) (hu : Z ≤ 8*j*(spatialAllowance B h R D Z/h)*X₀) :
    Z ≤ R^4*D := by
  have hr₀ : 1 ≤ R := by linarith
  have he := allowance_ge hB hh hr₀ hD hz
  have hb := zero_lt_one.trans_le hB
  have he' := (mul_pos hb hh).trans_le he
  refine absorb_distance hB hr hD hz (hu.trans ?_)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 8))
      (div_nonneg he'.le hh.le)) hW' (zero_le_one.trans hW) (by positivity)).trans ?_
  unfold spatialAllowance
  exact le_of_eq (by field_simp; ring)

lemma piece_allowance (hB : 1 ≤ B) (hr : 1000*B ≤ R) (hj : (j:ℝ) ≤ 2*R)
    (hh : 0 < h) (he : h ≤ E) (he' : E ≤ 2*B*h)
    (hk : e ≤ 3*j*E) : e-E+2*h ≤ R^4*h := by
  have hr₀ : 1 ≤ R := by linarith
  have hr' := zero_lt_one.trans_le hr₀
  have h₁ : 12*R*B+2 ≤ R^4 := by
    have h₂ := pow_le_pow_right₀ hr₀ (by decide : (2:ℕ) ≤ 4)
    have h₃ := one_le_mul_of_one_le_of_one_le hr₀ hB
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hr hr'.le]
  linarith only [hk,he,hh,mul_le_mul_of_nonneg_right hj (hh.trans_le he).le,
    mul_le_mul_of_nonneg_left he' hr'.le,mul_le_mul_of_nonneg_right h₁ hh.le]

end Chord

end TetrominoDeposition.Cell
