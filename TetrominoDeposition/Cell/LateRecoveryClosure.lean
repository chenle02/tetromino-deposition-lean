/-
Le Chen. The late contact recursion from fixed-site recovery. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateRecoveryTime
public import TetrominoDeposition.Cell.FixedRecoveryCosts

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Competition

universe u

namespace LateBound

/-- Absorb the polynomial number of sites and successful choices at
the same exponent 1 − η. Enlarge the prefactor of the tail as well. -/
lemma factor_bound {A η : ℝ} (ha : 1 ≤ A) (hη : η < 1) :
    ∃ C : ℝ, A ≤ C ∧ ∀ h : ℝ, 1 ≤ h →
      factor A h η ≤ C * Real.exp (C * h^(1-η)) := by
  obtain ⟨K, hk, poly⟩ := FixedCount.fee_poly ha 0
  let δ := 1-η
  have hd : 0 < δ := by unfold δ; linarith
  let C := max (2*K) (K/δ + A)
  have h1 : 2*K ≤ C := le_max_left _ _
  have h2 : K/δ + A ≤ C := le_max_right _ _
  have h3 : A ≤ C := le_trans (le_add_of_nonneg_left (by positivity)) h2
  refine ⟨C, h3, fun h hh => ?_⟩
  let d := (FixedCount.budget A h : ℝ)
  have hd1 : 1 ≤ d := (one_le_mul_of_one_le_of_one_le ha
    (Real.one_le_rpow (by linarith : 1 ≤ 1+h) (by positivity))).trans (Nat.le_ceil _)
  have he : 1 ≤ Real.exp (A * h^δ) := Real.one_le_exp_iff.mpr (by positivity)
  have h4 : 2*d+1 ≤ d * (A * Real.exp (A * h^δ)) * (2*d+1) :=
    le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le hd1 (one_le_mul_of_one_le_of_one_le ha he))
  have h5 : Real.log h * K + A * h^δ ≤ C * h^δ := by
    have hl := mul_le_mul_of_nonneg_right (Real.log_le_rpow_div (by positivity : 0 ≤ h) hd)
      (by positivity : 0 ≤ K)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
    rw [add_mul]
    exact add_le_add (hl.trans_eq (by ring)) le_rfl
  calc
    factor A h η ≤ 2 * FixedCount.fee A h 0 * Real.exp (A * h^δ) := by
      change 2*d+1 + d * (A * Real.exp (A * h^δ)) * (2*d+1) ≤
        2 * (d * ((2*d+1) * (1+d)^0) * A) * Real.exp (A * h^δ)
      linarith
    _ ≤ 2 * (K * h^K) * Real.exp (A * h^δ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (poly h hh) (by norm_num))
        (Real.exp_nonneg _)
    _ = 2*K * Real.exp (Real.log h * K + A * h^δ) := by
      rw [Real.rpow_def_of_pos (by positivity : 0 < h) K, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul h1 (Real.exp_le_exp.mpr h5) (by positivity) (by linarith)

end LateBound

/-- The late two-source recursion at every weight order, conditional
on the sitewise success and failure estimates at fixed time and price. -/
theorem lateRecoverySupply : LateRecoverySupply.{u} := by
  intro α _ hr
  obtain ⟨η, he, he', recover⟩ := hr
  refine ⟨η, he, he', fun ω hw hw' => ?_⟩
  obtain ⟨P₀, hp, step⟩ := recover ω hw hw'
  refine ⟨P₀, hp, fun P hP => ?_⟩
  obtain ⟨A, B, D, c, H, ha, hb, hd, hc, hh, site⟩ := step P hP
  obtain ⟨C, hC, hcost⟩ := LateBound.factor_bound ha he'
  refine fun p => ⟨C, B, D, c, H, ha.trans hC, hb, hd, hc, hh,
    fun Ω _ μ _ N M hm t ht n hn h hH => ?_⟩
  have hn' : 1 ≤ (n:ℤ) := by exact_mod_cast hn
  have h1 := hh.trans hH
  refine (LateBound.integrate hm hn' p ha hb h1 (site Ω μ N M hm t ht n hn h hH)).trans ?_
  refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hcost h h1)) _) ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun l => ?_
  unfold LateBound.kernel
  split
  · rw [mul_assoc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _
  · simp

end TetrominoDeposition.Cell
