/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.PrefixBudget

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

lemma budget_scale (hr : 1 ≤ R) (r q : ℝ) (hr' : 0 < r) :
    stripBudget R r q ≤ R^(-(12000:ℝ))*r^(-q) :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr (by norm_num))
    (Real.rpow_nonneg hr'.le _)

lemma grid_probability (hr : 10000 ≤ R) (hp : 1 ≤ r)
    (hj : (j:ℝ) ≤ 2*R) (hF : (f.card:ℝ) ≤ 3*R^4) (q : ℝ) :
    j*(f.card*(8*stripBudget R r q))+stripBudget R r q ≤ R^(-(12000:ℝ))*r^(-q) := by
  have hr' : 1 ≤ R := by linarith
  have hR := zero_lt_one.trans_le hr'
  have h₀ := budget_pos hR (zero_lt_one.trans_le hp) q
  have h₁ : (j:ℝ)*f.card*8+1 ≤ R^20 := by
    have ha := mul_le_mul hj hF (Nat.cast_nonneg f.card) (by positivity)
    have hb := pow_le_pow_right₀ hr' (by decide : (6:ℕ) ≤ 20)
    have hc := mul_le_mul_of_nonneg_right hr (show 0 ≤ R^5 by positivity)
    have hd : 1 ≤ R^5 := one_le_pow₀ hr'
    linarith only [ha,hb,hc,hd]
  refine le_trans (b:=R^20*stripBudget R r q) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right h₁ h₀.le]
  unfold stripBudget
  rw [← mul_assoc,← Real.rpow_natCast,← Real.rpow_add hR]
  exact le_of_eq (by norm_num)

end Chord

end TetrominoDeposition.Cell
