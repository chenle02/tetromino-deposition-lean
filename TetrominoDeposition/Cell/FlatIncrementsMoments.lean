/-
Le Chen. Moments of order 2j of flat increments from the weighted increments, via the price
identity `priceMoments`. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FlatIncrementsGrowth
public import TetrominoDeposition.Cell.PriceMomentsClosure

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell.FlatIncrements

open Graphical Competition

/-- (1 + |x|)^m ≤ 2^m (1 + |x|^m). -/
lemma one_add_pow_le (m : ℕ) (x : ℝ) : (1 + |x|)^m ≤ 2^m * (1 + |x|^m) := by
  rcases le_total |x| 1 with h | h
  · calc (1 + |x|)^m ≤ 2^m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ ≤ 2^m * (1 + |x|^m) := le_mul_of_one_le_right (by positivity)
          (by linarith [pow_nonneg (abs_nonneg x) m])
  · calc (1 + |x|)^m ≤ (2 * |x|)^m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = 2^m * |x|^m := mul_pow _ _ _
      _ ≤ 2^m * (1 + |x|^m) := by gcongr; linarith

/-- The constant of `growth_of_increments`: it depends only on j, C and K₁. -/
def growthConstant (j : ℕ) (C K₁ : ℝ) : ℝ :=
  ((1 + max K₁ 0) ^ (j:ℝ)⁻¹ +
    (2*j:ℝ) * (2*j-1) * max C 0 * (2^(2*j) : ℝ) ^ (1 - (j:ℝ)⁻¹) / j) ^ j

/-- The recursion of Chapter 15 on real sequences. B is the moment of order 2j, S the moment of
(1+|X|)^(2j) and d the increment of the excess functions. -/
theorem growth_of_increments {j : ℕ} (hj : 1 ≤ j) {C K₁ : ℝ} {B S : ℕ → ℝ}
    {d : ℕ → ℤ → ℝ}
    (hB : ∀ n, 1 ≤ n → 0 ≤ B n)
    (hS : ∀ n, 1 ≤ n → 0 ≤ S n ∧ S n ≤ 2^(2*j) * (1 + B n))
    (hd : ∀ n, 1 ≤ n → ∀ a, 0 ≤ d n a)
    (hhas : ∀ n, 1 ≤ n → HasSum (fun a => curvature (2*j) a * d n a) (B (n+1) - B n))
    (hsum : ∀ n, 1 ≤ n → Summable fun a : ℤ => (1 + |(a:ℝ)|)^(2*j-2) * d n a)
    (hw : ∀ n, 1 ≤ n → ∑' a : ℤ, (1 + |(a:ℝ)|)^(2*j-2) * d n a ≤ C * S n ^ (1 - (j:ℝ)⁻¹))
    (h1 : B 1 ≤ K₁) :
    ∀ n, 1 ≤ n → B n ≤ growthConstant j C K₁ * (n:ℝ)^j := by
  have hj0 : j ≠ 0 := by omega
  have hjr : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
  have e1 : (0:ℝ) ≤ 1 - (j:ℝ)⁻¹ := by
    have : (j:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj)
    linarith
  have hm1 : (0:ℝ) ≤ 2*j-1 := by
    have : (1:ℝ) ≤ j := by exact_mod_cast hj
    linarith
  set V : ℕ → ℝ := fun n => 1 + B n with hV
  set D := (2*j:ℝ) * (2*j-1) * max C 0 * (2^(2*j) : ℝ) ^ (1 - (j:ℝ)⁻¹) with hD
  have hk : (0:ℝ) ≤ (2*j:ℝ) * (2*j-1) := mul_nonneg (by positivity) hm1
  have hD0 : 0 ≤ D :=
    mul_nonneg (mul_nonneg hk (le_max_right C 0)) (Real.rpow_nonneg (by positivity) _)
  have hVpos : ∀ n, 1 ≤ n → 1 ≤ V n := fun n hn => by simp only [hV]; linarith [hB n hn]
  have hrec : ∀ n, 1 ≤ n → V (n+1) ≤ V n + D * V n ^ (1 - (j:ℝ)⁻¹) := by
    intro n hn
    have hcurv : ∀ a : ℤ, curvature (2*j) a ≤ (2*j:ℝ) * (2*j-1) * (1 + |(a:ℝ)|)^(2*j-2) :=
      fun a => by
        have := (priceMoments.{0}.1 (2*j) (even_two_mul j) (by omega) a).2
        push_cast at this
        exact this
    have hg := ((hsum n hn).mul_left ((2*j:ℝ) * (2*j-1))).hasSum
    have hle : B (n+1) - B n ≤ (2*j:ℝ) * (2*j-1) *
        ∑' a : ℤ, (1 + |(a:ℝ)|)^(2*j-2) * d n a := by
      rw [← tsum_mul_left]
      refine hasSum_le (fun a => ?_) (hhas n hn) hg
      calc curvature (2*j) a * d n a
          ≤ ((2*j:ℝ) * (2*j-1) * (1 + |(a:ℝ)|)^(2*j-2)) * d n a :=
            mul_le_mul_of_nonneg_right (hcurv a) (hd n hn a)
        _ = (2*j:ℝ) * (2*j-1) * ((1 + |(a:ℝ)|)^(2*j-2) * d n a) := by ring
    obtain ⟨hS0, hS1⟩ := hS n hn
    have hSr : S n ^ (1 - (j:ℝ)⁻¹) ≤
        (2^(2*j) : ℝ) ^ (1 - (j:ℝ)⁻¹) * V n ^ (1 - (j:ℝ)⁻¹) := by
      rw [← Real.mul_rpow (by positivity) (by linarith [hVpos n hn])]
      exact Real.rpow_le_rpow hS0 hS1 e1
    have hw' : ∑' a : ℤ, (1 + |(a:ℝ)|)^(2*j-2) * d n a ≤
        max C 0 * ((2^(2*j) : ℝ) ^ (1 - (j:ℝ)⁻¹) * V n ^ (1 - (j:ℝ)⁻¹)) :=
      (hw n hn).trans (mul_le_mul (le_max_left C 0) hSr (Real.rpow_nonneg hS0 _)
        (le_max_right C 0))
    have h3 := mul_le_mul_of_nonneg_left hw' hk
    have e : D * V n ^ (1 - (j:ℝ)⁻¹) = (2*j:ℝ) * (2*j-1) *
        (max C 0 * ((2^(2*j) : ℝ) ^ (1 - (j:ℝ)⁻¹) * V n ^ (1 - (j:ℝ)⁻¹))) := by
      simp only [hD]; ring
    have e2 : V (n+1) - V n = B (n+1) - B n := by simp only [hV]; ring
    linarith
  have hG := growth hj hD0 hVpos hrec
  have hc0 : 0 ≤ V 1 ^ (j:ℝ)⁻¹ + D / j :=
    add_nonneg (Real.rpow_nonneg (by linarith [hVpos 1 le_rfl]) _) (div_nonneg hD0 hjr.le)
  have hV1 : V 1 ≤ 1 + max K₁ 0 := by
    simp only [hV]; linarith [le_max_left K₁ 0]
  have hc1 : V 1 ^ (j:ℝ)⁻¹ + D / j ≤ (1 + max K₁ 0) ^ (j:ℝ)⁻¹ + D / j :=
    add_le_add_left
      (Real.rpow_le_rpow (by linarith [hVpos 1 le_rfl]) hV1 (inv_nonneg.mpr hjr.le)) _
  intro n hn
  calc B n ≤ V n := by simp only [hV]; linarith
    _ ≤ (V 1 ^ (j:ℝ)⁻¹ + D / j) ^ j * (n:ℝ)^j := hG n hn
    _ ≤ growthConstant j C K₁ * (n:ℝ)^j := by
        unfold growthConstant
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hc1 j) (by positivity)

end TetrominoDeposition.Cell.FlatIncrements
