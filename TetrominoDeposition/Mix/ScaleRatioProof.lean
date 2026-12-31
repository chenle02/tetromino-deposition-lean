/-
Le Chen. E:mix-14 with common constants. The doubling of the scale is
iterated; the upper half was proved with the scale. Book, Chapter 19, L:mix-a9.
-/
module

public import TetrominoDeposition.Mix.ScaleDoubling
public import TetrominoDeposition.Mix.ShortfallProof

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Ages (Diagram)

universe v

/-- **E:mix-14 with common constants.** -/
theorem uniformScaleRatio (hS : UniformScale.{v}) (hd : UniformDisplacement.{v})
    (hsh : UniformShortfall.{v}) : UniformScaleRatio.{v} := by
  obtain ⟨J, s₁, hJ, h₁, hdbl⟩ := scale_doubling hd hsh
  obtain ⟨_, _, s₂, -, -, -, hS⟩ := hS
  have J1 : (1:ℝ) < J := by exact_mod_cast hJ
  have J0 : (0:ℝ) < J := one_pos.trans J1
  have lJ : 0 < Real.log J := Real.log_pos J1
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / Real.log J, max s₁ s₂, div_pos l2 lJ, h₁.trans (le_max_left _ _),
    fun S _ X r s A B hr hrs hA hB => ?_⟩
  have r₁ : s₁ ≤ r := (le_max_left _ _).trans hr
  have r₂ : s₂ ≤ r := (le_max_right _ _).trans hr
  have r0 : 0 < r := one_pos.trans_le (h₁.trans r₁)
  have s0 : 0 < s := r0.trans_le hrs
  refine ⟨?_, IsScale.ratio_le r0 hrs hA hB⟩
  have iter : ∀ (n : ℕ) (t C : ℝ), (J:ℝ) ^ n * r ≤ t → IsScale X t C → 2 ^ n * A ≤ C := by
    intro n
    induction n with
    | zero =>
      intro t C ht hC
      rw [pow_zero, one_mul] at ht ⊢
      exact IsScale.age_mono r0 ht hA hC
    | succ n ih =>
      intro t C ht hC
      have hn : r ≤ (J:ℝ) ^ n * r := le_mul_of_one_le_left r0.le (one_le_pow₀ J1.le)
      obtain ⟨E, hE, -⟩ := (hS S X _ (r₂.trans hn)).1
      have h := hdbl S X _ t E C (r₁.trans hn) (by rw [pow_succ'] at ht; linarith) hE hC
      have := ih _ E le_rfl hE
      rw [pow_succ']
      linarith
  have x1 : 1 ≤ s / r := (one_le_div r0).2 hrs
  have x0 : 0 < s / r := one_pos.trans_le x1
  set n := ⌊Real.log (s / r) / Real.log J⌋₊
  have n1 : (n:ℝ) * Real.log J ≤ Real.log (s / r) :=
    (le_div_iff₀ lJ).1 (Nat.floor_le (div_nonneg (Real.log_nonneg x1) lJ.le))
  have hn : (J:ℝ) ^ n ≤ s / r := by
    rw [← Real.log_le_log_iff (pow_pos J0 n) x0, Real.log_pow]
    exact n1
  have h := iter n s B ((le_div_iff₀ r0).1 hn) hB
  have p : (s / r) ^ (Real.log 2 / Real.log J) ≤ 2 ^ (n + 1) := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos x0 _) (by positivity), Real.log_rpow x0,
      Real.log_pow, div_mul_eq_mul_div, mul_div_assoc, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ l2.le
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have q : 2 ^ n ≤ B / A := (le_div_iff₀ hA.scale_pos).2 h
  rw [pow_succ] at p
  linarith

/-- **L:mix-a9**, the whole statement. -/
theorem deviationSupply : DeviationSupply.{v} := fun hS hf hu hl hd hg =>
  have hv := uniformDeviation hS hl hu hd hg
  have hsh := uniformShortfall hS hf hd hv
  ⟨hv, hsh, uniformScaleRatio hS hd hsh⟩

end TetrominoDeposition.Mix
