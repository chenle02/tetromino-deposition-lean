/-
Le Chen. The Gaussian comparison with constants chosen before the law. T:mix-order, Book,
Chapter 19, L:mix-maxima and L:mix-a26. The comparison follows sections 32 and 38 of the
all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.CommonAnchor
public import TetrominoDeposition.Gaussian.CommonMoments
public import TetrominoDeposition.Gaussian.CommonSquaresClosure
public import TetrominoDeposition.Gaussian.ReplacementClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

universe u

/-- The constant of one block. The variance per step enters through an upper bound. -/
def blockConst (C K S : ℝ) (hi : ℝ≥0) : ℝ := 10*K + 3*(1+C+C) + (1+S) + thirdAbs hi

/-- One block at the rounded scales, with the first length depending on δ, β and that of
the averages of squares. -/
lemma common_cut {δ β : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/2) (hb : 0 < β)
    (hu : β < min (δ/4) (1/4)) (n₁ : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {c C K S : ℝ} {hi : ℝ≥0}, 0 < c → 0 < C → 0 < K → 0 < S →
      ∀ (μ : Law) [IsProbabilityMeasure μ] {D : ℝ≥0}, D ≤ hi →
      ProfileBounds μ c C → MixedBound μ δ K → SquaresBound μ D β S n₁ →
      ∀ n : ℕ, N ≤ n →
      let τ := (n:ℝ)^(-β/300)
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧ 0 < τ ∧ τ ≤ 1 ∧ Real.sqrt d ≤ Real.sqrt n * τ^3 ∧
        cutBound μ D n d τ (blockConst C K S hi * ((d:ℝ)/n) * τ) := by
  obtain ⟨n₂, hn₂, hs⟩ := block_scale hδ hd hb hu
  refine ⟨max n₁ n₂, hn₂.trans (le_max_right _ _), ?_⟩
  intro c C K S hi hc hC hK hS μ _ D hD hp hmix hq n hn τ
  have hp' := hp.input hc hC
  have hn' := hn₂.trans ((le_max_right n₁ n₂).trans hn)
  have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  let l := ⌊(n:ℝ) ^ (1-β) + 1/2⌋₊
  let h := (l:ℝ) / n
  let m := ⌈h ^ (-(1:ℝ)/2)⌉₊
  obtain ⟨hl, hm, hfit, hh, ht, htu, hr, hsmall, hdec, hfive⟩ :=
    hs n ((le_max_right n₁ n₂).trans hn)
  obtain ⟨hj, he⟩ := (hq n ((le_max_left n₁ n₂).trans hn)).2.2 0
  have hln : l ≤ n := le_trans (Nat.le_mul_of_pos_left l hm) hfit
  have hk : 2 * (K * ((5*(n:ℝ))^(1-δ)/n)) / h ≤ 10*K*(h*τ) := by
    rw [div_le_iff₀ hh]
    have hu' : (5*(n:ℝ))^(1-δ)/n ≤ 5 * (h^2*τ) :=
      hfive.trans (mul_le_mul_of_nonneg_left hdec (by norm_num))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' hK.le)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  refine ⟨m*l, Nat.mul_pos hm hl, hfit, ht, htu, ?_, ?_⟩
  · rw [mul_comm (Real.sqrt n), ← div_le_iff₀ (Real.sqrt_pos.mpr hpos),
      ← Real.sqrt_div (Nat.cast_nonneg _), Nat.cast_mul, mul_div_assoc]
    exact hr
  intro J hJ hj' g a
  obtain ⟨-, hi₂, hle⟩ := block_comparison hp' hp.wave hn' hl hm hh ht htu hr hJ g a
    (fun j hj => hmix.anchor hp.2.2.1 hn' hl hln (Nat.cast_nonneg _)
      (by exact_mod_cast (Nat.mul_le_mul_right l hj.le).trans hfit) J hJ hj') hk hj
    (he.trans (mul_le_mul_of_nonneg_left hsmall hS.le))
  rw [integral_prod_symm _ hi₂] at hle
  rw [Nat.cast_mul (α := ℝ≥0), Nat.cast_mul (α := ℝ), mul_div_assoc (m:ℝ) (l:ℝ)]
  refine le_trans hle ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_) ht.le
  · exact add_le_add le_rfl (thirdAbs_mono hD)
  · exact mul_nonneg (Nat.cast_nonneg _) hh.le

theorem commonComparison : CommonComparison := by
  intro δ hδ hd
  have hb : 0 < δ/8 := by positivity
  have hu : δ/8 < min (δ/4) (1/4) := lt_min (by linarith) (by linarith)
  refine ⟨δ/8/600, by positivity, ?_⟩
  intro c C K S n₁ hi hc hC hK hS
  obtain ⟨p, hp', hm⟩ := replacement_moment hb
  obtain ⟨N, hN, h⟩ := common_cut hδ hd hb hu n₁
  let M := ∫ z : ℝ, |z|^p ∂gaussianReal 0 hi
  have hM : 0 ≤ M := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  let B := blockConst C K S hi
  have hB : 0 < B := by
    have := thirdAbs_nonneg hi
    unfold B blockConst
    positivity
  obtain ⟨A, hA, hpow⟩ := replacement_power hb
    (show 0 < (1+4*C) + 3*B + (1+3*M) by positivity)
  refine ⟨A, N, hA, hN, ?_⟩
  intro μ _ D _ hD hp hmix hsq ν _ hw n hn I hI hs f
  obtain ⟨d, hd₁, hdn, ht, ht1, hr, hcut⟩ := h hc hC hK hS μ hD hp hmix hsq n hn
  have hn1 := hN.trans hn
  refine ⟨offered_integrable hI f (fun i => (hp.2.1 i).1),
    offered_integrable hI f (fun i => (walk_mean hw i).1), le_trans ?_ (hpow n hn1)⟩
  have h₁ := hp.round hC hd₁ hdn hs ht ht1 hr hI f
  have h₂ := grid_comparison (hp.input hc hC) hw hcut hB ht hd₁ hdn hI hs (gridOffer I d f)
  have h₃ := walk_round_error hw hd₁ hdn hs ht ht1 hr hp' (hm n hn1) hI f
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (gauss_abs_mono hD p) (by norm_num : (0:ℝ) ≤ 3)))
    (mul_nonneg (Real.sqrt_nonneg n) ht.le))
  refine (compare_bridge h₁ h₂ h₄).trans_eq ?_
  unfold M B
  ring

/-- The part of the comparison that mentions neither the clocks nor the fraction. -/
theorem commonGaussian : CommonGaussian.{u} := ⟨commonVariance, commonSquares, commonComparison⟩

end TetrominoDeposition.Gaussian
