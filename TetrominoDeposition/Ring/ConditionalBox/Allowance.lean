/-
Le Chen. Summing the level allowances and the last mesh error in the line box. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.Target
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Box

private lemma allowance_geometric {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∃ L : ℝ, ∀ k : ℕ, (∑ j ∈ Finset.range (k+1), (1 + (j : ℝ)) * q^j) ≤ L := by
  have h₁ := summable_geometric_of_lt_one hq.le hq'
  have h₂ : Summable (fun j : ℕ => (j : ℝ) * q^j) := by
    have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq]
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  refine ⟨(∑' j : ℕ, q^j) + ∑' j : ℕ, (j : ℝ) * q^j, fun k => ?_⟩
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  exact add_le_add (h₁.sum_le_tsum _ (fun _ _ => by positivity))
    (h₂.sum_le_tsum _ (fun _ _ => by positivity))

private lemma allowance_ratio {B : ℝ → ℝ} {t₀ a R T : ℝ} (hr : firstRatios B t₀ a R)
    (hT : t₀ ≤ T) {j : ℕ} (hj : t₀ ≤ T / 2^j) :
    B (T / 2^j) ≤ B T * R * (((2 : ℝ)^a)⁻¹)^j := by
  have hT' : 0 < T := lt_of_lt_of_le zero_lt_one (hr.1.trans hT)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hr.2.2.1
  have ht : T / 2^j ≤ T := div_le_self hT'.le (one_le_pow₀ one_le_two)
  have h := (hr.2.2.2.2.2 _ _ hj ht).1
  rw [div_div_cancel₀ hT'.ne', ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm (B _)]
  exact (div_le_div_iff₀ hR (hr.2.2.2.1 _ hj)).mp h

/-- The first ratios give geometric decay in the level. The last mesh
contributes a bounded error absorbed using the positive value at the cutoff. -/
lemma allowance_exists {B : ℝ → ℝ} {t₀ a R H : ℝ} (hr : firstRatios B t₀ a R)
    (hH : 0 < H) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (T U : ℝ) (k : ℕ), t₀ ≤ T → 1 ≤ U →
      (∀ j ≤ k, t₀ ≤ T / 2^j) → T / 2^k ≤ 2*t₀ → ∀ v : ℝ, 0 ≤ v →
      v ≤ 96 * Real.exp 1 →
      2 * (∑ j ∈ Finset.range (k+1), H * (U + (j:ℝ)) * B (T / 2^j)) +
        2 * v * (T / 2^k) ≤ K * B T * U := by
  let q := ((2 : ℝ)^a)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hr.2.1)
  obtain ⟨L,hL⟩ := allowance_geometric hq hq'
  have ht₀ : 0 < t₀ := lt_of_lt_of_le zero_lt_one hr.1
  have hb := hr.2.2.2.1 t₀ le_rfl
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hr.2.2.1
  let M := 2 * (96 * Real.exp 1) * (2*t₀) / B t₀
  refine ⟨max 1 (2 * (H * R * L) + M), le_max_left _ _, ?_⟩
  intro T U k hT hU hk hlast v hv hv'
  have ht := ht₀.trans_le hT
  have hu := zero_lt_one.trans_le hU
  have hB := hr.2.2.2.1 T hT
  have hsum : (∑ j ∈ Finset.range (k+1), H * (U + (j:ℝ)) * B (T / 2^j)) ≤
      H * R * L * (B T * U) := by
    calc
      _ ≤ H * R * (B T * U) * (∑ j ∈ Finset.range (k+1), (1 + (j:ℝ)) * q^j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hd := hk j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        have hj' : U + (j:ℝ) ≤ U * (1 + (j:ℝ)) := by
          rw [mul_add, mul_one]
          exact add_le_add le_rfl (le_mul_of_one_le_left (Nat.cast_nonneg j) hU)
        calc
          _ ≤ H * (U * (1 + (j:ℝ))) * (B T * R * q^j) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hj' hH.le) (allowance_ratio hr hT hd)
              (hr.2.2.2.1 _ hd).le (by positivity)
          _ = _ := by ring
      _ ≤ H * R * (B T * U) * L := mul_le_mul_of_nonneg_left (hL k) (by positivity)
      _ = _ := by ring
  have hend : 2 * v * (T / 2^k) ≤ M * (B T * U) := by
    have hm : B t₀ ≤ B T := hr.2.2.2.2.1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT
    calc
      _ ≤ 2 * (96 * Real.exp 1) * (2*t₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv' (by positivity)) hlast
          (by positivity) (by positivity)
      _ = M * B t₀ := (div_mul_cancel₀ _ hb.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm.trans (le_mul_of_one_le_right hB.le hU))
        (by unfold M; positivity)
  calc
    _ ≤ 2 * (H * R * L * (B T * U)) + M * (B T * U) :=
      add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) hend
    _ = (2 * (H * R * L) + M) * B T * U := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le) hu.le

end TetrominoDeposition.Ring.Box
