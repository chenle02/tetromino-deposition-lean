/-
Le Chen. Proof of E:mix-41: one variable per interval bounds the reward
of a path with a price for its motion between two ages, both layers included.
-/
module

public import TetrominoDeposition.Mix.PathEvents
public import TetrominoDeposition.Mix.PathReader
import TetrominoDeposition.Mix.PathCuts
import TetrominoDeposition.Cell.PhysicalModulusCuts
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.PathMotion

open Ages Graphical Cell
open Ages (Diagram)
open Cell.PhysicalModulus (modOrdCut_of_route modOrdCut_at_right)

/-- The constant of E:mix-41 at ordinary cuts. -/
def motionBound (K : ℝ) : ℝ := 3 * K * (1 + Real.log 4 + Real.log (32 * K + 1))

/-- Off half of the price, a path that starts within one unit of the centre and moves by v pays the
logarithm of its next start. -/
lemma log_start {K v ρ : ℝ} (hK : 0 ≤ K) (hv : 0 ≤ v) (h0 : 0 ≤ ρ) (hρ : ρ ≤ 1 + v) :
    K * Real.log (3 + ρ) ≤ K * Real.log 4 + K * Real.log (32 * K + 1) + v / 32 := by
  have h₁ := log_absorb (M := 2 * K) (ρ := 1) (v := v) (by positivity) zero_le_one hv
  have h₂ : K * Real.log (3 + ρ) ≤ K * Real.log (3 + (1 + v)) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hK
  rw [show 16 * (2 * K) + 1 = 32 * K + 1 by ring, show (3:ℝ) + 1 = 4 by norm_num] at h₁
  linarith

section OnePoint

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S} {e t z n H W a U : ℝ} {J : ℕ}
  {B : ℕ → ℝ}

/-- The level of a part of length h. -/
lemma level_exists (ht : 0 < t) {h : ℝ} (ht' : h ≤ t) (J : ℕ) :
    ∃ i ≤ J, h ≤ 2 * (t / 2 ^ i) ∧ (i = J ∨ t / 2 ^ i < h) := by
  induction J with
  | zero => exact ⟨0, le_rfl, by simp only [pow_zero, div_one]; linarith, .inl rfl⟩
  | succ J ih =>
    obtain ⟨i, hi, h₁, h₂⟩ := ih
    rcases h₂ with rfl | h₂
    · by_cases hc : h ≤ t / 2 ^ i
      · refine ⟨i+1, le_rfl, ?_, .inl rfl⟩
        rwa [show 2 * (t / 2 ^ (i+1)) = t / 2 ^ i by rw [pow_succ]; field_simp]
      · exact ⟨i, i.le_succ, h₁, .inr (not_le.1 hc)⟩
    · exact ⟨i, hi.trans J.le_succ, h₁, .inr h₂⟩

/-- **E:mix-41 at ordinary cuts**, on a point where all tests hold. The path has three parts: from y
to p, from p to p' and from p' to x. The part in the middle pays for its motion. -/
theorem motion_cut (T : Tests X ω e t z n H W (2 ^ (-a)) J B) (ha : 0 < a) (ha4 : a ≤ 1/4)
    (hU : 1 ≤ U) (hJ : t / 2 ^ J ≤ U) (ht : 1 ≤ t) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ t) {l₁ l₂ l₃ : List ℤ} {x p' p y q₁ q₂ q₃ : ℤ} (hy : |(y:ℝ) - z| ≤ B 0 ^ 2)
    (h₁ : runs X ω e (e + s) l₁ x p' q₁) (h₂ : runs X ω (e + s) (e + r) l₂ p' p q₂)
    (h₃ : runs X ω (e + r) (e + t) l₃ p y q₃) :
    pathValue X t (B 0) (q₁ + q₂ + q₃) +
      1 / (64 * U) * (|(p':ℝ) - p| / (B 0 ^ 2 * ((r - s + 1/2) / t) ^ a)) ≤
        motionBound (partBound (H + W) (2 ^ (-a))) * (n + 1) := by
  have ht0 : 0 < t := by linarith
  have hB1 := T.one_le 0 (Nat.zero_le _)
  have hB := one_pos.trans_le hB1
  have hn := T.level
  set A := B 0 with hAd
  set K := partBound (H + W) (2 ^ (-a)) with hKd
  have hK : 0 ≤ K := partBound_nonneg (add_nonneg T.factor T.inner) T.ratio.1
  obtain ⟨i, hi, hi₁, hi₂⟩ := level_exists ht0 (show r - s ≤ t by linarith) J
  have hBi := one_pos.trans_le (T.one_le i hi)
  -- the three parts
  have g₃ := T.part (i := 0) (Nat.zero_le _) (hs.trans hsr) hr le_rfl
    (by rw [pow_zero, div_one]; linarith) h₃
  have g₂ := T.part hi hs hsr hr hi₁ h₂
  have g₁ := T.part (i := 0) (s := 0) (Nat.zero_le _) le_rfl hs (hsr.trans hr)
    (by rw [pow_zero, div_one]; linarith) (by rwa [add_zero])
  rw [← hAd, ← hKd] at g₁ g₂ g₃
  -- the scale of the level against the length of the part in the middle
  have hθ : ((2:ℝ) ^ (-a)) ^ i ≤ 2 * U * ((r - s + 1/2) / t) ^ a := by
    have h2 : ((2:ℝ) ^ i)⁻¹ ≤ 2 * U * ((r - s + 1/2) / t) := by
      have hx : t / 2 ^ i ≤ 2 * U * (r - s + 1/2) := by
        rcases hi₂ with rfl | h
        · nlinarith
        · nlinarith
      rw [mul_div_assoc', le_div_iff₀ ht0, inv_mul_eq_div]
      exact hx
    have hq : 0 ≤ (r - s + 1/2) / t := by
      have : 0 ≤ r - s := by linarith
      positivity
    calc ((2:ℝ) ^ (-a)) ^ i = (((2:ℝ) ^ i)⁻¹) ^ a := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast 2 i,
            ← Real.rpow_neg two_pos.le, ← Real.rpow_mul two_pos.le]
          congr 1
          ring
      _ ≤ (2 * U * ((r - s + 1/2) / t)) ^ a :=
          Real.rpow_le_rpow (by positivity) h2 ha.le
      _ = (2 * U) ^ a * ((r - s + 1/2) / t) ^ a := Real.mul_rpow (by positivity) hq
      _ ≤ (2 * U) ^ (1:ℝ) * ((r - s + 1/2) / t) ^ a := by
          gcongr
          · linarith
          · linarith
      _ = _ := by rw [Real.rpow_one]
  have hBiu : B i ≤ 4 * U * ((r - s + 1/2) / t) ^ a * A := by
    have h := T.upper 0 i (Nat.zero_le _) hi
    rw [Nat.sub_zero, ← hAd] at h
    nlinarith [mul_le_mul_of_nonneg_right hθ hB.le]
  have hBi2 : B i ≤ 2 * A := by
    have h := T.upper 0 i (Nat.zero_le _) hi
    have : ((2:ℝ) ^ (-a)) ^ (i - 0) ≤ 1 := pow_le_one₀ T.ratio.1.le T.ratio.2.le
    rw [← hAd] at h
    nlinarith
  -- the logarithms
  set v₃ := |(p:ℝ) - y| / A ^ 2 with hv₃
  set v₂ := |(p':ℝ) - p| / A ^ 2 with hv₂
  have hv₃0 : 0 ≤ v₃ := by positivity
  have hv₂0 : 0 ≤ v₂ := by positivity
  have hA2 : 0 < A ^ 2 := by positivity
  have hy1 : |(y:ℝ) - z| / A ^ 2 ≤ 1 := (div_le_one hA2).2 hy
  have hp1 : |(p:ℝ) - z| / A ^ 2 ≤ 1 + v₃ := by
    have h := div_le_div_of_nonneg_right (abs_sub_le (p:ℝ) y z) hA2.le
    rw [add_div] at h
    linarith
  have hp2 : |(p':ℝ) - z| / A ^ 2 ≤ 1 + (v₃ + v₂) := by
    have h := div_le_div_of_nonneg_right (abs_sub_le (p':ℝ) p z) hA2.le
    rw [add_div] at h
    linarith
  have k₃ := log_start hK (le_refl (0:ℝ)) (by positivity) (hy1.trans (by linarith))
  have k₂ := log_start hK hv₃0 (by positivity) hp1
  have k₁ := log_start hK (add_nonneg hv₃0 hv₂0) (by positivity) hp2
  -- the prices in units of A
  have e₃ : |(p:ℝ) - y| / (8 * A) = v₃ / 8 * A := by rw [hv₃]; field_simp
  have e₂ : v₂ / 16 * A ≤ |(p':ℝ) - p| / (8 * B i) := by
    rw [show v₂ / 16 * A = |(p':ℝ) - p| / (8 * (2 * A)) by rw [hv₂]; field_simp; ring]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
  have hqpos : 0 < ((r - s + 1/2) / t) ^ a := by
    have : 0 < r - s + 1/2 := by linarith
    positivity
  have e₄ : 1 / (64 * U) * (|(p':ℝ) - p| / (A ^ 2 * ((r - s + 1/2) / t) ^ a)) * A ≤
      |(p':ℝ) - p| / (16 * B i) := by
    rw [show 1 / (64 * U) * (|(p':ℝ) - p| / (A ^ 2 * ((r - s + 1/2) / t) ^ a)) * A =
      |(p':ℝ) - p| / (16 * (4 * U * ((r - s + 1/2) / t) ^ a * A)) by field_simp; ring]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
  have e₅ : |(p':ℝ) - p| / (8 * B i) = 2 * (|(p':ℝ) - p| / (16 * B i)) := by field_simp; ring
  have e₁ : 0 ≤ |(x:ℝ) - p'| / (8 * A) := by positivity
  have hg : gain X t (q₁ + q₂ + q₃) =
      gain X (s - 0) q₁ + gain X (r - s) q₂ + gain X (t - r) q₃ := by
    rw [← gain_add, ← gain_add]
    congr 1
    ring
  have hV : pathValue X t A (q₁ + q₂ + q₃) = gain X t (q₁ + q₂ + q₃) / A := rfl
  have hL4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hLK : 0 ≤ Real.log (32 * K + 1) := Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  have main : gain X t (q₁ + q₂ + q₃) +
      1 / (64 * U) * (|(p':ℝ) - p| / (A ^ 2 * ((r - s + 1/2) / t) ^ a)) * A ≤
        motionBound K * (n + 1) * A := by
    have m₁ := mul_le_mul_of_nonneg_right k₁ hB.le
    have m₂ := mul_le_mul_of_nonneg_right k₂ hB.le
    have m₃ := mul_le_mul_of_nonneg_right k₃ hB.le
    have m₄ : 0 ≤ 3 * K * (Real.log 4 + Real.log (32 * K + 1)) * n * A := by positivity
    have m₅ : 0 ≤ v₃ * A := by positivity
    have m₆ : 0 ≤ v₂ * A := by positivity
    unfold motionBound
    rw [hg]
    linarith
  rw [hV]
  have := div_le_div_of_nonneg_right main hB.le
  rw [add_div, mul_div_cancel_right₀ _ hB.ne', mul_div_cancel_right₀ _ hB.ne'] at this
  exact this

end OnePoint

end TetrominoDeposition.Mix.PathMotion
