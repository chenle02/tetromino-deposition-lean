/-
Le Chen. L:mix-a49, the constants. Bounds that are polynomials in the visit radius K, the
ratio J of two successive lengths, the small velocities at all lengths from n^(ξ/2) on, and
the budget V at two lengths. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NestedPowersTarget
public import TetrominoDeposition.Mix.NestedNumbers
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Filter Topology

namespace TetrominoDeposition.Mix.Nested

/-! ### Polynomial bounds -/

/-- F is at most a polynomial in K, for K ≥ 1. -/
def Poly (F : ℝ → ℝ) : Prop := ∃ (M : ℝ) (g : ℕ), 1 ≤ M ∧ ∀ K : ℝ, 1 ≤ K → F K ≤ M * (1 + K) ^ g

namespace Poly

variable {F G : ℝ → ℝ}

lemma const (c : ℝ) : Poly fun _ => c :=
  ⟨max 1 c, 0, le_max_left _ _, fun _ _ => by rw [pow_zero, mul_one]; exact le_max_right _ _⟩

lemma id : Poly fun K => K := ⟨1, 1, le_rfl, fun K _ => by rw [pow_one, one_mul]; linarith⟩

lemma add (hF : Poly F) (hG : Poly G) : Poly fun K => F K + G K := by
  obtain ⟨M, g, hM, h⟩ := hF
  obtain ⟨M', g', hM', h'⟩ := hG
  refine ⟨M + M', g + g', by linarith, fun K hK => ?_⟩
  have h1 : (1:ℝ) ≤ 1 + K := by linarith
  have e₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_add_right g g'))
    (show 0 ≤ M by linarith)
  have e₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_add_left g' g))
    (show 0 ≤ M' by linarith)
  linarith [h K hK, h' K hK]

lemma mul (hF : Poly F) (hG : Poly G) (h0 : ∀ K, 1 ≤ K → 0 ≤ G K) :
    Poly fun K => F K * G K := by
  obtain ⟨M, g, hM, h⟩ := hF
  obtain ⟨M', g', hM', h'⟩ := hG
  refine ⟨M * M', g + g', one_le_mul_of_one_le_of_one_le hM hM', fun K hK => ?_⟩
  have h1 : (0:ℝ) ≤ 1 + K := by linarith
  calc F K * G K ≤ M * (1 + K) ^ g * (M' * (1 + K) ^ g') :=
        mul_le_mul (h K hK) (h' K hK) (h0 K hK) (by positivity)
    _ = _ := by rw [pow_add]; ring

lemma pow (hF : Poly F) (h0 : ∀ K, 1 ≤ K → 0 ≤ F K) (n : ℕ) : Poly fun K => F K ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hF h0

end Poly

/-! ### The ratio of two lengths -/

/-- J is so large that a slow interval that is J times shorter has a quarter of the displacement. -/
lemma ratio_choice (B₀ R : ℝ) {b : ℝ} (hb : b < 1 / 2) :
    ∃ J : ℝ, 1 < J ∧ B₀ * (1 / J * (R * J ^ b) ^ 2) ≤ 1 / 4 := by
  have h1 : Tendsto (fun J : ℝ => B₀ * R ^ 2 * J ^ (-(1 - 2 * b))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < 1 - 2 * b by linarith)).const_mul (B₀ * R ^ 2)
  obtain ⟨J, hJ, hJ1⟩ := ((h1.eventually_le_const (show (0:ℝ) < 1 / 4 by norm_num)).and
    (eventually_gt_atTop 1)).exists
  refine ⟨J, hJ1, le_trans (le_of_eq ?_) hJ⟩
  have hJ0 : 0 < J := by linarith
  rw [show -(1 - 2 * b) = b * 2 - 1 by ring, Real.rpow_sub_one hJ0.ne', Real.rpow_mul hJ0.le,
    Real.rpow_two]
  ring

/-- For small κ the budget changes by at most 3/2 from one length to the next. -/
lemma small_power {J : ℝ} (hJ : 1 < J) (k : ℕ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ, 0 < κ → κ ≤ κ₀ → (J ^ κ) ^ k ≤ 3 / 2 := by
  have hl := Real.log_pos hJ
  have h32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  refine ⟨Real.log (3 / 2) / (Real.log J * (k + 1)), by positivity, fun κ h0 h1 => ?_⟩
  have hJ0 : 0 < J := by linarith
  rw [le_div_iff₀ (by positivity)] at h1
  rw [← Real.rpow_mul_natCast hJ0.le, ← Real.log_le_log_iff (by positivity) (by norm_num),
    Real.log_rpow hJ0]
  nlinarith [mul_pos h0 hl]

/-! ### The budget -/

variable {κ Z r s T h : ℝ}

lemma ratio_one (hr : 0 < r) (hT : 0 < T) : 1 ≤ max (T / r) (r / T) := by
  rcases le_total r T with h | h
  · exact ((one_le_div hr).2 h).trans (le_max_left _ _)
  · exact ((one_le_div hT).2 h).trans (le_max_right _ _)

lemma budget_one (hκ : 0 ≤ κ) (hZ : 1 ≤ Z) (hr : 0 < r) (hT : 0 < T) :
    1 ≤ shellAllowance κ Z r T :=
  one_le_mul_of_one_le_of_one_le hZ (Real.one_le_rpow (ratio_one hr hT) hκ)

/-- The budget at two lengths whose ratio is at most J. -/
lemma budget_step (hκ : 0 ≤ κ) (hZ : 1 ≤ Z) (hr : 0 < r) (hh : 0 < h) (hhT : h ≤ T) {J : ℝ}
    (hJ : 1 ≤ J) (hT : T ≤ J * h) :
    shellAllowance κ Z r T ≤ J ^ κ * shellAllowance κ Z r h := by
  have hT0 : 0 < T := by linarith
  have h1 : max (T / r) (r / T) ≤ J * max (h / r) (r / h) := by
    refine max_le ?_ ?_
    · calc T / r ≤ J * h / r := div_le_div_of_nonneg_right hT hr.le
        _ = J * (h / r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    · calc r / T ≤ r / h := div_le_div_of_nonneg_left hr.le hh hhT
        _ ≤ max (h / r) (r / h) := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_left (by linarith [ratio_one hr hh]) hJ
  have h0 : 0 ≤ max (h / r) (r / h) := by linarith [ratio_one hr hh]
  unfold shellAllowance
  calc Z * max (T / r) (r / T) ^ κ ≤ Z * (J * max (h / r) (r / h)) ^ κ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1 hκ) (by linarith)
    _ = _ := by rw [Real.mul_rpow (by linarith) h0]; ring

/-- The ratio r / T is at most the exponential of the budget. -/
lemma ratio_exp (hκ : 0 < κ) (hZ : 1 ≤ Z) (hr : 0 < r) (hT : 0 < T) :
    r / T ≤ Real.exp (shellAllowance κ Z r T / κ) := by
  have h0 : 0 < r / T := by positivity
  rw [← Real.log_le_iff_le_exp h0, le_div_iff₀ hκ]
  have h1 : Real.log (r / T) * κ ≤ (r / T) ^ κ := by
    have h2 := Real.add_one_le_exp (Real.log (r / T) * κ)
    rw [← Real.rpow_def_of_pos h0] at h2
    linarith
  have h3 : (r / T) ^ κ ≤ max (T / r) (r / T) ^ κ :=
    Real.rpow_le_rpow h0.le (le_max_right _ _) hκ.le
  exact h1.trans (h3.trans (le_mul_of_one_le_left (by positivity) hZ))

/-- **Small velocities.** For all lengths T from n^(ξ/2) to W n^P, a power of the budget is small
against a power of T. -/
lemma velocity_small {δ ξ P W rs H : ℝ} {k : ℕ} (hδ : 0 < δ) (hξ : 0 < ξ) (hξP : ξ < P)
    (hW : 1 ≤ W) (hZ : 1 ≤ Z) (hrs : 1 ≤ rs) (hH : 0 ≤ H) (hκ : 0 < κ)
    (hsmall : κ * k * P ≤ δ * ξ / 4) : ∃ n₀ : ℝ, 2 ≤ n₀ ∧ ∀ n r T : ℝ, n₀ ≤ n → n ^ ξ ≤ r →
      r ≤ n ^ P → n ^ (ξ / 2) ≤ T → T ≤ W * n ^ P →
        rs ≤ T ∧ H * shellAllowance κ Z r T ^ k * (rs / T) ^ δ < 1 := by
  let c := H * (Z * W ^ κ) ^ k * rs ^ δ
  have hP : 0 < P := hξ.trans hξP
  have h1 : Tendsto (fun n : ℝ => c * n ^ (-(δ * ξ / 4))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < δ * ξ / 4 by positivity)).const_mul c
  have h2 : ∀ᶠ n : ℝ in atTop, rs ≤ n ^ (ξ / 2) :=
    (tendsto_rpow_atTop (show 0 < ξ / 2 by positivity)).eventually_ge_atTop rs
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((h1.eventually_lt_const one_pos).and h2)
  refine ⟨max 2 n₁, le_max_left _ _, fun n r T hn hr hr' hT hT' => ?_⟩
  obtain ⟨g₁, g₂⟩ := hn₁ n ((le_max_right _ _).trans hn)
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn0 : 0 < n := by linarith
  have hrs' : rs ≤ T := g₂.trans hT
  refine ⟨hrs', lt_of_le_of_lt ?_ g₁⟩
  have hr1 : 1 ≤ r := (Real.one_le_rpow (by linarith) hξ.le).trans hr
  have hT1 : 1 ≤ T := hrs.trans hrs'
  have hnP : 0 < n ^ P := by positivity
  have hm : max (T / r) (r / T) ≤ W * n ^ P := max_le ((div_le_self (by linarith) hr1).trans hT')
    ((div_le_self (by linarith) hT1).trans (hr'.trans (le_mul_of_one_le_left hnP.le hW)))
  have hm0 : 0 ≤ max (T / r) (r / T) :=
    zero_le_one.trans (ratio_one (by linarith) (by linarith))
  have hV : shellAllowance κ Z r T ≤ Z * W ^ κ * n ^ (P * κ) := by
    unfold shellAllowance
    calc _ ≤ Z * (W * n ^ P) ^ κ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm0 hm hκ.le) (by linarith)
      _ = _ := by rw [Real.mul_rpow (by linarith) hnP.le, ← Real.rpow_mul hn0.le]; ring
  have hV0 : 0 ≤ shellAllowance κ Z r T :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hm0 _)
  have hVk : shellAllowance κ Z r T ^ k ≤ (Z * W ^ κ) ^ k * n ^ (δ * ξ / 4) := by
    calc _ ≤ (Z * W ^ κ * n ^ (P * κ)) ^ k := pow_le_pow_left₀ hV0 hV k
      _ = (Z * W ^ κ) ^ k * n ^ (P * κ * k) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hn0.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by linarith)) (by positivity)
  have hrT : (rs / T) ^ δ ≤ rs ^ δ * n ^ (-(δ * ξ / 2)) := by
    have hnn : 0 < n ^ (ξ / 2) := by positivity
    calc (rs / T) ^ δ ≤ (rs / n ^ (ξ / 2)) ^ δ := Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left (by linarith) hnn hT) hδ.le
      _ = _ := by
        rw [Real.div_rpow (by linarith) hnn.le, ← Real.rpow_mul hn0.le, div_eq_mul_inv,
          ← Real.rpow_neg hn0.le]
        congr 2; ring
  calc H * shellAllowance κ Z r T ^ k * (rs / T) ^ δ ≤
        H * ((Z * W ^ κ) ^ k * n ^ (δ * ξ / 4)) * (rs ^ δ * n ^ (-(δ * ξ / 2))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hVk hH) hrT (by positivity) (by positivity)
    _ = c * (n ^ (δ * ξ / 4) * n ^ (-(δ * ξ / 2))) := by simp only [c]; ring
    _ = _ := by rw [← Real.rpow_add hn0]; congr 2; ring

/-! ### The displacement from one length to the next -/

/-- The new displacement in units of the new budget. -/
lemma step_bound {θ H c y y' u v v' G : ℝ} {k : ℕ} (hθ : 1 / 4 ≤ θ) (hy : 0 ≤ y)
    (hv : 0 ≤ v) (hG : 0 ≤ G) (hH : 0 ≤ H) (hc : 0 ≤ c)
    (hstep : y' ≤ θ * y ∨ y' ≤ H * u) (hlog : H * u ≤ y / 4 + c * (1 + H) ^ 2 * v ^ k)
    (hyv : y ≤ G * v ^ k) (hvv : v ^ k ≤ 3 / 2 * v' ^ k) :
    y' ≤ 3 / 2 * (θ * G + c * (1 + H) ^ 2) * v' ^ k := by
  have h0 : 0 ≤ c * (1 + H) ^ 2 := by positivity
  have h1 : 0 ≤ c * (1 + H) ^ 2 * v ^ k := by positivity
  have h2 : 1 / 4 * y ≤ θ * y := mul_le_mul_of_nonneg_right hθ hy
  have h3 : y' ≤ θ * y + c * (1 + H) ^ 2 * v ^ k := by
    rcases hstep with h | h <;> linarith
  have hθ0 : 0 ≤ θ := by linarith
  calc y' ≤ θ * (G * v ^ k) + c * (1 + H) ^ 2 * v ^ k :=
        h3.trans (by linarith [mul_le_mul_of_nonneg_left hyv hθ0])
    _ = (θ * G + c * (1 + H) ^ 2) * v ^ k := by ring
    _ ≤ (θ * G + c * (1 + H) ^ 2) * (3 / 2 * v' ^ k) :=
        mul_le_mul_of_nonneg_left hvv (by positivity)
    _ = _ := by ring

end TetrominoDeposition.Mix.Nested
