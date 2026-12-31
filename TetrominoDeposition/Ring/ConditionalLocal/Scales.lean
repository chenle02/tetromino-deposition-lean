/-
Le Chen. Duration, loss and radius estimates for dyadic returns at one site. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLocal.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Returns

private lemma mesh_allowance {B : ℝ → ℝ} {t₀ a R T d : ℝ}
    (hr : Box.firstRatios B t₀ a R) (hT : t₀ ≤ T) (hd : d ≤ a) :
    T^d ≤ (t₀^a * R / B t₀) * B T := by
  have ht := zero_lt_one.trans_le hr.1
  have hb := hr.2.2.2.1 t₀ le_rfl
  have hR := zero_lt_one.trans_le hr.2.2.1
  have h := (hr.2.2.2.2.2 t₀ T le_rfl hT).1
  rw [Real.div_rpow (ht.le.trans hT) ht.le, div_div] at h
  refine (Real.rpow_le_rpow_of_exponent_le (hr.1.trans hT) hd).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hb, mul_comm (t₀^a * R)]
  exact (div_le_div_iff₀ (by positivity) hb).mp h

private lemma level_bounds {B : ℝ → ℝ} {t₀ a R C q T d u : ℝ} {j : ℕ}
    (hr : Box.firstRatios B t₀ a R) (hC : 1 ≤ C) (hT : t₀ ≤ T)
    (hd : 0 < d) (ha : d+d ≤ a) (hu : 1 ≤ u) (ht : t₀ ≤ T^d)
    (hl : T^d ≤ T / 2^j) (hp : C * R * u^q ≤ ((2 : ℝ)^j)^d) :
    let l := T / 2^j
    C * u^q ≤ l ∧ C * B l * u^q ≤ B T * (((2 : ℝ)^d)⁻¹)^j ∧
      C * (B l)^2 * u^q ≤ (B T)^2 := by
  intro l
  have hpos := zero_lt_one.trans_le (hr.1.trans hT)
  have hR := zero_lt_one.trans_le hr.2.2.1
  have hX : 1 ≤ (2 : ℝ)^j := one_le_pow₀ one_le_two
  have hXT : (2 : ℝ)^j ≤ T :=
    (one_le_div (by positivity : 0 < (2 : ℝ)^j)).mp ((hr.1.trans ht).trans hl)
  have hl' : l ≤ T := div_le_self hpos.le hX
  have hb := hr.2.2.2.1 l (ht.trans hl)
  have hB := hr.2.2.2.1 T hT
  have hratio := (hr.2.2.2.2.2 _ _ (ht.trans hl) hl').1
  rw [div_div_cancel₀ hpos.ne'] at hratio
  have hcharge : C * B l * u^q * ((2 : ℝ)^j)^d ≤ B T := by
    apply le_of_mul_le_mul_right _ hR
    calc
      _ = C * R * u^q * ((2 : ℝ)^j)^d * B l := by ring
      _ ≤ ((2 : ℝ)^j)^d * ((2 : ℝ)^j)^d * B l :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) hb.le
      _ ≤ ((2 : ℝ)^j)^a * B l := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hX)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX ha) hb.le
      _ ≤ _ := (div_le_div_iff₀ hR hb).mp hratio
  refine ⟨?_,?_,?_⟩
  · calc
      C * u^q ≤ C * R * u^q :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hC)
          hr.2.2.1) (Real.rpow_nonneg (zero_le_one.trans hu) _)
      _ ≤ ((2 : ℝ)^j)^d := hp
      _ ≤ T^d := Real.rpow_le_rpow (zero_le_one.trans hX) hXT hd.le
      _ ≤ l := hl
  · rw [inv_pow, Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr hcharge
  · have hcost : C * B l * u^q ≤ B T :=
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hX hd.le)).trans hcharge
    have hm : B l ≤ B T := hr.2.2.2.2.1 (ht.trans hl) hT hl'
    calc
      _ = C * B l * u^q * B l := by ring
      _ ≤ B T * B T := mul_le_mul hcost hm hb.le hB.le
      _ = _ := (sq _).symm

/-- The tested levels start at m and end at k. Each return fits inside
the prescribed band, and its loss is bounded by a geometric sequence. -/
lemma scales {B : ℝ → ℝ} {t₀ a R C q U : ℝ} (hr : Box.firstRatios B t₀ a R)
    (hC : 1 ≤ C) (hq : 1 ≤ q) (hU : 1 ≤ U) :
    ∃ (m : ℕ) (ρ M S : ℝ), 0 < ρ ∧ ρ < 1 ∧ 0 < M ∧ t₀ ≤ S ∧
      ∀ T : ℝ, S ≤ T → ∃ k : ℕ, m ≤ k ∧ T / 2^k ≤ M * B T ∧
        ∀ j : ℕ, m ≤ j → j ≤ k →
          let l := T / 2^j
          let u := parameter U j
          C * u^q ≤ l ∧ C * B l * u^q ≤ B T * ρ^j ∧ C * (B l)^2 * u^q ≤ (B T)^2 := by
  let d := min (a/2) (1/2)
  have hd : 0 < d := lt_min (half_pos hr.2.1) (by norm_num)
  have hd' : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ha : d+d ≤ a := by linarith only [show d ≤ a/2 from min_le_left _ _]
  obtain ⟨m,hm⟩ := parameter_growth hC hr.2.2.1 hq hU hd
  obtain ⟨S,hS,mesh⟩ := power_mesh hr.1 hd hd' m
  have ht := zero_lt_one.trans_le hr.1
  have hR := zero_lt_one.trans_le hr.2.2.1
  have hb := hr.2.2.2.1 t₀ le_rfl
  refine ⟨m, ((2 : ℝ)^d)⁻¹, 2 * (t₀^a * R / B t₀), S, by positivity,
    inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hd), by positivity, hS, ?_⟩
  intro T hT
  obtain ⟨hcut,k,hk,levels,hend⟩ := mesh T hT
  refine ⟨k,hk,?_,?_⟩
  · rw [mul_assoc]
    exact hend.trans (mul_le_mul_of_nonneg_left
      (mesh_allowance hr (hS.trans hT) (by linarith only [hd,ha])) zero_le_two)
  · intro j hj hj'
    exact level_bounds hr hC (hS.trans hT) hd ha (parameter_one hU j)
      hcut (levels j hj') (hm j hj)

end TetrominoDeposition.Ring.Returns
