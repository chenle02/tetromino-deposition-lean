/-
Le Chen. Counting possible initial bins before summing over records. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PanelAccount
public import TetrominoDeposition.Shells.Diameter.GridCover
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

open Diameter (grid grid_mem grid_card)

lemma start_idx {S : Scales} {s y D : ℝ} {k : ℕ} {x : ℤ} (hw : 1 ≤ S.W s)
    (hD : 2 ≤ D) (hx : x ∈ siteWindow y (3*(D*k*S.W s))) :
    idx S s ⌊y⌋ x ∈ grid (3*D*k+2) := by
  change |(x:ℝ)-y| ≤ 3*(D*k*S.W s) at hx
  have hx' := abs_le.mp hx
  have hd : 0 ≤ D := by linarith
  have ht := Int.le_ceil (S.W s)
  have hl := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3*D*(k:ℝ))
  have hu : 0 < (⌈S.W s⌉:ℝ) := zero_lt_one.trans_le (hw.trans ht)
  have hb := site_bounds (idx_mem hw ⌊y⌋ x)
  rw [grid_mem,abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ hu
    linarith only [hb.2,hx'.1,hl,hu,Int.floor_le y]
  · apply le_of_mul_le_mul_right _ hu
    linarith only [hb.1,hx'.2,hl,hw,ht,Int.lt_floor_add_one y]

lemma enough_bins {D : ℝ} (hD : 2 ≤ D) :
    ∀ᶠ k : ℕ in atTop, ((grid (3*D*k+2)).card:ℝ) ≤ Real.exp k := by
  have hd : 0 < D := by linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (36*D+12))] with k hk
  have hp := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg k)
  have he := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ((k:ℝ)/2)) 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at he
  refine (grid_card (by linarith only [show 0 ≤ 3*D*(k:ℝ) by positivity] :
    1 ≤ 3*D*(k:ℝ)+2)).trans ?_
  linarith only [he,hp,hk,hd]

lemma start_union {D : ℝ} (hD : 2 ≤ D) (A : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ {μ : Measure AxisZ} [IsProbabilityMeasure μ] (E : ℤ → Set AxisZ),
      (∀ i, μ.real (E i) ≤ Real.exp (-A*k) * Real.exp (-(k:ℝ))) →
        μ.real (⋃ i ∈ grid (3*D*k+2), E i) ≤ Real.exp (-A*k) := by
  filter_upwards [enough_bins hD] with k hk μ _ E hE
  refine (measureReal_biUnion_finset_le _ E).trans ((Finset.sum_le_sum fun i _ => hE i).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

end TetrominoDeposition.Shells.Common
