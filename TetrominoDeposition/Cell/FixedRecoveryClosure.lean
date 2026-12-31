/-
Le Chen. The single-source recursion from fixed-site estimates. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedRecoveryCosts
public import TetrominoDeposition.Cell.FixedRecoveryShort

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

open FixedCount

/-- Sum over sites in the original law and include the short search.
The sitewise estimates before the observation are still an input. -/
theorem fixedRecoverySupply : FixedRecoverySupply.{u} := by
  intro α _ hr
  obtain ⟨lam₀, ω, P₀, hl, hl1, hw, hw1, hp, recover⟩ := hr
  refine ⟨lam₀, ω, P₀, hl, hl1, hw, hw1, hp, fun P hP j => ?_⟩
  obtain ⟨A, B, D, c, H, ha, hb, hd, hc, hh, site⟩ := recover P hP j
  obtain ⟨K, hk, poly⟩ := fee_poly ha j
  obtain ⟨R, decay⟩ := FixedCount.decay (K := K) hc (show 0 < 1-ω by linarith)
  obtain ⟨L, _, short⟩ := short_search.{u} j
  obtain ⟨C, hC, hk', cost⟩ := coefficient (K := K) (L := L) (P := P) ha j (1-lam₀)
  refine ⟨C, B, D, c/2, max H (D*R), hC, hb, hd, half_pos hc,
    hh.trans (le_max_left _ _), fun Ω _ μ _ N M hm t s hst y h hH hs => ?_⟩
  have h0 := (le_max_left _ _).trans hH
  have h1 := hh.trans h0
  dsimp only
  rcases le_or_gt (2 * h^P) ((t:ℝ) - s) with ht | ht
  · have hrec := site Ω μ N M hm t s hst y h h0 hs ht
    refine (accounting hm hst ha hrec).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      exact (mul_le_mul_of_nonneg_right (poly h h1) (Real.exp_nonneg _)).trans
        ((le_max_right _ _).trans (cost h h1))
    · rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun l => ?_
      split
      · next hcut =>
        have hu : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
        have hu' : R ≤ (2:ℝ)^l :=
          le_of_mul_le_mul_left (((le_max_right H _).trans hH).trans hcut) (by positivity)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_natCast_mul (by norm_num)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        refine le_trans (mul_le_mul_of_nonneg_right (poly _ hu) (Real.exp_nonneg _)) ?_
        rw [mul_assoc]
        exact mul_le_mul hk' (decay _ hu hu') (by positivity) (by positivity)
      · simp
  · have hx := Real.one_le_rpow h1 (show 0 ≤ P by linarith)
    refine (short Ω μ N M α hm t s hst y h _ hx ht.le).trans ?_
    refine le_trans ?_ le_self_add
    refine le_trans (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (cost h h1))) ?_
    exact le_mul_of_one_le_right (by positivity) le_self_add

end TetrominoDeposition.Cell
