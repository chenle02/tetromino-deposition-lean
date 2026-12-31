/-
Le Chen. C2 of P:sh-contacts. Fourth root from the integer cutoff, including cutoff
zero. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorLowerTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter

namespace TetrominoDeposition.Sh.Lower

open Graphical

private lemma quarter {L t a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (ht : 0 ≤ t) (hL : 0 ≤ L)
    (hb : d * (⌊a*t / (1+L)^2⌋₊ : ℝ) ≤ 70 * (1+L) * L) :
    (a*d/(70+d))^(1/4:ℝ) * t^(1/4:ℝ) ≤ 1+L := by
  have h₁ : d * (a*t / (1+L)^2) ≤ (70+d) * (1+L)^2 := by
    have hf := mul_le_mul_of_nonneg_left
      (Nat.lt_floor_add_one (a*t / (1+L)^2)).le hd.le
    have one : 1 ≤ (1+L)^2 := by nlinarith
    linarith only [hf, hb, mul_le_mul_of_nonneg_left one hd.le, hL]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h₁
  have h₂ : a*d/(70+d) * t ≤ (1+L)^4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring : a*d*t = d*(a*t)))
      (h₁.trans_eq (by ring))
  have h₃ := Real.rpow_le_rpow (by positivity) h₂ (by norm_num : (0:ℝ) ≤ 1/4)
  rw [Real.mul_rpow (by positivity) ht, ← Real.rpow_natCast_mul (by positivity),
    show (↑(4:ℕ) : ℝ)*(1/4) = 1 by norm_num, Real.rpow_one] at h₃
  exact h₃

/-- Reserve half the coefficient to absorb both the additive one and
the fixed error in the physical column. -/
lemma quarter_threshold {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (K : ℝ) (T : Time) :
    ∃ (b : ℝ) (U : Time), 0 < b ∧ T ≤ U ∧
      ∀ t : Time, U ≤ t → ∀ L : ℝ, 0 ≤ L →
      d * (⌊a*(t:ℝ) / (1+L)^2⌋₊ : ℝ) ≤ 70 * (1+L) * L →
      b * (t:ℝ)^(1/4:ℝ) ≤ L ∧ √(4*K) ≤ L := by
  let b := (a*d/(70+d)) ^ (1/4:ℝ)
  have hp : 0 < b := by unfold b; positivity
  obtain ⟨S,hS⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).const_mul_atTop hp).eventually_ge_atTop
      (2 + √(4*K)))
  refine ⟨b/2,max T S.toNNReal,by positivity,le_max_left _ _,?_⟩
  intro t ht L hL hb
  have hs : S ≤ (t:ℝ) :=
    (Real.le_coe_toNNReal S).trans (by exact_mod_cast (max_le_iff.mp ht).2)
  have he : 2 + √(4*K) ≤ b * (t:ℝ)^(1/4:ℝ) := hS _ hs
  have hi : b * (t:ℝ)^(1/4:ℝ) ≤ 1+L := quarter ha hd t.coe_nonneg hL hb
  constructor <;> linarith only [he,hi,Real.sqrt_nonneg (4*K)]

end TetrominoDeposition.Sh.Lower
