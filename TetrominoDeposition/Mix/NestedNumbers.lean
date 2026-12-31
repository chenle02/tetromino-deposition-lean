/-
Le Chen. L:mix-a49, the arithmetic of one step. The logarithm of the range of a path is at
most a multiple of its budget and of the logarithm of its displacement, and a power of this
logarithm costs only a small part of the displacement. All constants are polynomials in the
visit radius K. Book, Chapter 19.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix.Nested

lemma pow_half_exp (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k ≤ 2 ^ k * k.factorial * Real.exp (x / 2) := by
  have h := Real.pow_div_factorial_le_exp (x / 2) (by linarith) k
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h
  linarith

/-- The bound for the range that comes out of the cost: R appears on both sides, on the right only
through its logarithm. -/
def RangeLog (M f C κ D : ℝ) (m k : ℕ) : Prop :=
  ∀ K v y q ρ R : ℝ, 1 ≤ K → 1 ≤ v → 0 ≤ y → 1 ≤ ρ → ρ ≤ R →
    q ≤ (1 + K) * Real.exp (v / κ) →
      R = M * q + (1 + 2 * C * (1 + y) ^ m + M * (v + Real.log (2 + ρ)) ^ k + M * v ^ k) / f →
        Real.log (2 + R) ≤ D * (1 + K) * (v + Real.log (2 + y))

lemma range_log {M f C κ : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hC : 1 ≤ C) (hκ : 0 < κ) (m k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ RangeLog M f C κ D m k := by
  let F := (2:ℝ) ^ k * k.factorial
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    (by exact_mod_cast k.factorial_pos)
  let G := 2 + M + (1 + 2 * C + 2 * M * F) / f
  have hG : 1 ≤ G := by
    have : 0 ≤ (1 + 2 * C + 2 * M * F) / f := by positivity
    simp only [G]; linarith
  refine ⟨2 * (G + (1 + 1 / κ) + m), by have : 0 < 1 / κ := by positivity
                                        nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)], ?_⟩
  intro K v y q ρ R hK hv hy hρ hρR hq hR
  have hR0 : 1 ≤ R := hρ.trans hρR
  let L := Real.log (2 + R)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  let s := Real.exp (L / 2)
  have hs1 : 1 ≤ s := Real.one_le_exp (by linarith)
  have hs2 : s * s = 2 + R := by
    rw [← Real.exp_add, add_halves]; exact Real.exp_log (by linarith)
  let a := Real.exp ((1 + 1 / κ) * v)
  have hκ' : 0 < 1 / κ := by positivity
  have ha1 : 1 ≤ a := Real.one_le_exp (by positivity)
  let b := (2 + y) ^ m
  have hb1 : 1 ≤ b := one_le_pow₀ (by linarith)
  let U := (1 + K) * a * b * s
  have hK1 : 1 ≤ 1 + K := by linarith
  have hKa : 1 ≤ (1 + K) * a := one_le_mul_of_one_le_of_one_le hK1 ha1
  have hKab : 1 ≤ (1 + K) * a * b := one_le_mul_of_one_le_of_one_le hKa hb1
  have hU1 : 1 ≤ U := one_le_mul_of_one_le_of_one_le hKab hs1
  have hlog : Real.log (2 + ρ) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hlog0 : 0 ≤ Real.log (2 + ρ) := Real.log_nonneg (by linarith)
  -- the four terms
  have t₁ : q ≤ U := by
    have h1 : Real.exp (v / κ) ≤ a := Real.exp_le_exp.2 (by
      have : v / κ = 1 / κ * v := by ring
      rw [this]; nlinarith)
    calc q ≤ (1 + K) * a := hq.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
      _ ≤ (1 + K) * a * b := le_mul_of_one_le_right (by linarith) hb1
      _ ≤ U := le_mul_of_one_le_right (by linarith) hs1
  have t₂ : (1 + y) ^ m ≤ U := by
    calc (1 + y) ^ m ≤ b := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ (1 + K) * a * b := le_mul_of_one_le_left (by linarith) hKa
      _ ≤ U := le_mul_of_one_le_right (by linarith) hs1
  have t₃ : (v + L) ^ k ≤ F * U := by
    refine (pow_half_exp k (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have h1 : Real.exp ((v + L) / 2) = Real.exp (v / 2) * s := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (v / 2) ≤ a := Real.exp_le_exp.2 (by nlinarith)
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    calc Real.exp (v / 2) ≤ a := h2
      _ ≤ (1 + K) * a := le_mul_of_one_le_left (by linarith) hK1
      _ ≤ _ := le_mul_of_one_le_right (by linarith) hb1
  have t₄ : (v + Real.log (2 + ρ)) ^ k ≤ F * U :=
    (pow_le_pow_left₀ (by linarith) (by linarith) k).trans t₃
  have t₅ : v ^ k ≤ F * U := (pow_le_pow_left₀ (by linarith) (by linarith) k).trans t₃
  have hsum : s * s ≤ G * U := by
    rw [hs2, hR]
    have h1 : (1 + 2 * C * (1 + y) ^ m + M * (v + Real.log (2 + ρ)) ^ k + M * v ^ k) / f ≤
        (1 + 2 * C + 2 * M * F) / f * U := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hf.le
      have e₂ := mul_le_mul_of_nonneg_left t₂ (show 0 ≤ 2 * C by linarith)
      have e₄ := mul_le_mul_of_nonneg_left t₄ (show 0 ≤ M by linarith)
      have e₅ := mul_le_mul_of_nonneg_left t₅ (show 0 ≤ M by linarith)
      linarith
    have h2 := mul_le_mul_of_nonneg_left t₁ (show 0 ≤ M by linarith)
    simp only [G]
    linarith
  have hsle : s ≤ G * ((1 + K) * a * b) := by
    refine le_of_mul_le_mul_right (hsum.trans_eq ?_) (by linarith : 0 < s)
    simp only [U]; ring
  have hfin := Real.log_le_log (by linarith) hsle
  rw [Real.log_mul (by linarith) (by linarith), Real.log_mul (by linarith) (by linarith),
    Real.log_mul (by linarith) (by linarith), Real.log_exp, Real.log_exp, Real.log_pow] at hfin
  have l₁ := Real.log_le_sub_one_of_pos (show 0 < G by linarith)
  have l₂ := Real.log_le_sub_one_of_pos (show 0 < 1 + K by linarith)
  have hly : 0 ≤ Real.log (2 + y) := Real.log_nonneg (by linarith)
  let u := v + Real.log (2 + y)
  have hu : 1 ≤ u := by simp only [u]; linarith
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hKu : 1 + K ≤ (1 + K) * u := le_mul_of_one_le_right (by linarith) hu
  have huK : u ≤ (1 + K) * u := le_mul_of_one_le_left (by linarith) hK1
  have g₁ : G ≤ G * u := le_mul_of_one_le_right (by linarith) hu
  have p₁ : L / 2 ≤ G + K + (1 + 1 / κ) * v + m * Real.log (2 + y) := by linarith
  have p₂ : (1 + 1 / κ) * v ≤ (1 + 1 / κ) * ((1 + K) * u) :=
    mul_le_mul_of_nonneg_left (le_trans (by simp only [u]; linarith) huK) (by positivity)
  have p₃ : m * Real.log (2 + y) ≤ m * ((1 + K) * u) :=
    mul_le_mul_of_nonneg_left (le_trans (by simp only [u]; linarith) huK) hm0
  have p₄ : G + K ≤ G * ((1 + K) * u) := by
    calc G + K ≤ G * (1 + K) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hKu (by linarith)
  calc L ≤ 2 * (G * ((1 + K) * u) + (1 + 1 / κ) * ((1 + K) * u) + m * ((1 + K) * u)) := by
        linarith
    _ = _ := by simp only [u]; ring

/-- A power of the logarithm of y costs a quarter of y. -/
lemma absorb_log (k : ℕ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ H v y : ℝ, 0 ≤ H → 1 ≤ v → 0 ≤ y →
    H * (v + Real.log (2 + y)) ^ k ≤ y / 4 + c * (1 + H) ^ 2 * v ^ k := by
  let F := (2:ℝ) ^ k * k.factorial
  have hF : 0 ≤ F := by positivity
  let g := (2:ℝ) ^ k * F
  refine ⟨g ^ 2 + 2 ^ k + 1, by nlinarith [sq_nonneg g, pow_pos (two_pos : (0:ℝ) < 2) k], ?_⟩
  intro H v y hH hv hy
  let l := Real.log (2 + y)
  have hl : 0 ≤ l := Real.log_nonneg (by linarith)
  let s := Real.exp (l / 2)
  have hs2 : s * s = 2 + y := by
    rw [← Real.exp_add, add_halves]; exact Real.exp_log (by linarith)
  have hvk : 1 ≤ v ^ k := one_le_pow₀ hv
  have h1 : (v + l) ^ k ≤ 2 ^ k * (v ^ k + F * s) := by
    refine (add_pow_le (by linarith) hl k).trans ?_
    have h2 : (2:ℝ) ^ (k-1) ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
    exact mul_le_mul h2 (by linarith [pow_half_exp k hl]) (by positivity) (by positivity)
  have h2 : H * g * s ≤ (2 + y) / 4 + (H * g) ^ 2 := by
    rw [← hs2]; nlinarith [sq_nonneg (s / 2 - H * g)]
  have h3 : H * (v + l) ^ k ≤ H * 2 ^ k * v ^ k + H * g * s := by
    calc _ ≤ H * (2 ^ k * (v ^ k + F * s)) := mul_le_mul_of_nonneg_left h1 hH
      _ = _ := by simp only [g]; ring
  have h4 : H * 2 ^ k + (H * g) ^ 2 + 1 / 2 ≤ (g ^ 2 + 2 ^ k + 1) * (1 + H) ^ 2 := by
    have : (0:ℝ) < 2 ^ k := by positivity
    have e : (g ^ 2 + 2 ^ k + 1) * (1 + H) ^ 2 - (H * 2 ^ k + (H * g) ^ 2 + 1 / 2) =
        g ^ 2 * (1 + 2 * H) + 2 ^ k * (1 + H + H ^ 2) + (1 / 2 + 2 * H + H ^ 2) := by ring
    have : 0 ≤ g ^ 2 * (1 + 2 * H) + 2 ^ k * (1 + H + H ^ 2) + (1 / 2 + 2 * H + H ^ 2) := by
      positivity
    linarith
  have h5 : (H * g) ^ 2 + 1 / 2 ≤ ((H * g) ^ 2 + 1 / 2) * v ^ k :=
    le_mul_of_one_le_right (by positivity) hvk
  have h6 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ v ^ k by linarith)
  have h7 : H * 2 ^ k * v ^ k + ((H * g) ^ 2 + 1 / 2) * v ^ k =
      (H * 2 ^ k + (H * g) ^ 2 + 1 / 2) * v ^ k := by ring
  linarith

end TetrominoDeposition.Mix.Nested
