/-
Le Chen. Choosing the number of equal intervals and the distance for a common shortfall. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLow.Target
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Shortfall

/-- The square-root upper ratio controls the band on each interval and
ensures that the sum of the k shortfalls covers the requested loss. -/
lemma scales {B : ℝ → ℝ} {t₀ a R δ t₁ K d : ℝ} (hr : Box.firstRatios B t₀ a R)
    (hδ : 0 < δ) (hK : 1 ≤ K) (hd : 1 ≤ d) :
    ∃ (k : ℕ) (A S : ℝ), 0 < k ∧ 1 ≤ A ∧ t₀ ≤ S ∧ ∀ s : ℝ, S ≤ s →
      let l := s / (k:ℝ)
      t₁ ≤ l ∧ d*(B s)^2 ≤ A*(B l)^2 ∧ K * B s ≤ (k:ℝ) * (δ * B l) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 ((K/δ)^2))
  have hk₁ : 1 ≤ (k : ℝ) := (le_max_left _ _).trans hk.le
  have hk₀ := zero_lt_one.trans_le hk₁
  have he := Real.sqrt_le_sqrt ((le_max_right _ _).trans hk.le)
  rw [Real.sqrt_sq (div_nonneg (zero_le_one.trans hK) hδ.le)] at he
  have hcost := (div_le_iff₀ hδ).mp he
  refine ⟨k, d*k, max t₀ (max t₀ t₁ * k), Nat.cast_pos.mp hk₀,
    one_le_mul_of_one_le_of_one_le hd hk₁, le_max_left _ _, ?_⟩
  intro s hs l
  obtain ⟨hs₀,hs₁⟩ := max_le_iff.mp hs
  have hs' := zero_lt_one.trans_le (hr.1.trans hs₀)
  have hl : max t₀ t₁ ≤ l := (le_div_iff₀ hk₀).mpr hs₁
  obtain ⟨hl₀,hl₁⟩ := max_le_iff.mp hl
  have h := (hr.2.2.2.2.2 (s / (k : ℝ)) s hl₀ (div_le_self hs'.le hk₁)).2
  rw [div_div_cancel₀ hs'.ne'] at h
  have hb : B s ≤ Real.sqrt k * B l := (div_le_iff₀ (hr.2.2.2.1 l hl₀)).mp h
  have hbs := hr.2.2.2.1 s hs₀
  refine ⟨hl₁,?_,?_⟩
  · have hw := pow_le_pow_left₀ hbs.le hb 2
    rw [mul_pow, Real.sq_sqrt hk₀.le] at hw
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (zero_le_one.trans hd)
  · calc
      _ ≤ (Real.sqrt k * δ) * (Real.sqrt k * B l) :=
        mul_le_mul hcost hb hbs.le (by positivity)
      _ = (Real.sqrt k)^2 * (δ * B l) := by ring
      _ = _ := by rw [Real.sq_sqrt hk₀.le]

lemma choose_distance {C r D K : ℝ} (hC : 1 ≤ C) (hr : 0 < r) (hD : 1 ≤ D)
    (hK : 1 ≤ K) (d₀ : ℝ) :
    ∃ d : ℝ, 1 ≤ d ∧ d₀ ≤ d ∧ 4*D ≤ d ∧ K ≤ (1/8)*d ∧
      (2*C)*Real.exp (-(r*d)) ≤ 1/2 := by
  let d := max d₀ (4*D + 8*K + 4*C/r)
  have hd : 4*D + 8*K + 4*C/r ≤ d := le_max_right _ _
  have hc : 0 < 4*C/r := by positivity
  have hlarge : 4*C ≤ r*d := by
    rw [mul_comm r, ← div_le_iff₀ hr]
    linarith only [hd,hD,hK]
  refine ⟨d, by linarith, le_max_left _ _, by linarith, by linarith, ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [hlarge, Real.add_one_le_exp (r*d)]

end TetrominoDeposition.Ring.Shortfall
