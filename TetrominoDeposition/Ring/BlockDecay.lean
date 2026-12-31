/-
Le Chen. From whole blocks to a power of the number of launches. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.RelaxationTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

def blockError (L : ℕ) (ρ : ℝ) (n : ℕ) := Real.sqrt ((1-ρ)^(n/(2*L)))

lemma blockError_bounds (L : ℕ) {ρ : ℝ} (hp : 0 ≤ ρ) (hu : ρ ≤ 1) (n : ℕ) :
    0 ≤ blockError L ρ n ∧ blockError L ρ n ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr ?_⟩
  exact pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self _ hp)

/-- Use a Bernoulli inequality with exponent 4L. The extra 2L
launches in the estimate account for rounding down to a whole block. -/
lemma blockError_le_pow (L : ℕ) [NeZero L] {ρ : ℝ}
    (hp : 0 < ρ) (hu : ρ ≤ 1/2) (n : ℕ) :
    blockError L ρ n ≤ 2 * (1 - ρ/(4*(L:ℝ)))^n := by
  have hL : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  let q := 1 - ρ/(4*(L:ℝ))
  have hv : ρ/(4*(L:ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hq : 0 ≤ q := sub_nonneg.mpr hv
  have hq1 : q ≤ 1 := sub_le_self _ (by positivity)
  have hb : 1-ρ ≤ q^(4*L) := by
    have hh := one_add_mul_le_pow (a := -(ρ/(4*(L:ℝ)))) (by linarith) (4*L)
    rw [Nat.cast_mul,Nat.cast_ofNat,← sub_eq_add_neg,mul_neg,mul_div_cancel₀ _ (by positivity),
      ← sub_eq_add_neg] at hh
    exact hh
  let m := n/(2*L)
  have he : (1-ρ)^m ≤ (q^(2*L*m))^2 := by
    rw [← pow_mul, show 2*L*m*2 = 4*L*m by ring, pow_mul]
    exact pow_le_pow_left₀ (by linarith) hb _
  have hhalf : 1 ≤ 2 * q^(2*L) := by
    have ha := pow_le_pow_of_le_one hq hq1 (show 2*L ≤ 4*L by omega)
    linarith
  have hn : n ≤ 2*L + 2*L*m := by
    have hh := Nat.mod_add_div n (2*L)
    have hl := Nat.mod_lt n (show 0 < 2*L by have := NeZero.pos L; omega)
    dsimp [m]
    omega
  calc
    _ ≤ q^(2*L*m) := (Real.sqrt_le_iff.mpr ⟨pow_nonneg hq _,he⟩)
    _ ≤ (2*q^(2*L))*q^(2*L*m) := le_mul_of_one_le_left (pow_nonneg hq _) hhalf
    _ = 2*q^(2*L+2*L*m) := by rw [pow_add,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq1 hn) (by norm_num)

end TetrominoDeposition.Ring
