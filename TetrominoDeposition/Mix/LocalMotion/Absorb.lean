/-
Le Chen. Motion test: a power of 2 + r in front of an exponential is
absorbed by doubling the power of δ. Book, Chapter 19. Arithmetic only.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace TetrominoDeposition.Mix.LocalMotion

/-- For x ≥ 1 the power x^s costs one constant against exp(b x). -/
lemma pow_le_exp {s b : ℝ} (hs : 0 < s) (hb : 0 < b) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ x : ℝ, 1 ≤ x → x ^ s ≤ M * Real.exp (b * x) := by
  refine ⟨Real.exp (max 0 (-(s * Real.log (b / s)))), Real.one_le_exp (le_max_left _ _), ?_⟩
  intro x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h := Real.log_le_sub_one_of_pos (show 0 < b / s * x by positivity)
  rw [Real.log_mul (by positivity) hx0.ne'] at h
  rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_left h hs.le
  have h2 : s * (b / s * x - 1) = b * x - s := by field_simp
  have h3 := le_max_right 0 (-(s * Real.log (b / s)))
  linarith

/-- A quantity that is at most one and at most K (2+r)^A exp(-c δ^D r) is at most a constant
times exp(-c δ^(2D) r / 2). -/
theorem absorb {A c D K : ℝ} (hA : 0 < A) (hc : 0 < c) (hD : 0 < D) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ r q : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ r → q ≤ 1 →
      q ≤ K * (2 + r) ^ A * Real.exp (-(c * δ ^ D * r)) →
        q ≤ C * Real.exp (-(c * δ ^ (2 * D) * r / 2)) := by
  obtain ⟨M, hM, h⟩ := pow_le_exp (s := 2 * A) (b := c / 2) (by positivity) (by positivity)
  refine ⟨max (Real.exp (c / 2)) (K * 3 ^ A * M), by positivity, ?_⟩
  intro δ r q hδ hδ1 hr hq h1
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let d := δ ^ D
  have hd : 0 < d := Real.rpow_pos_of_pos hδ D
  have hd1 : d ≤ 1 := Real.rpow_le_one hδ.le hδ1 hD.le
  have hdd : δ ^ (2 * D) = d ^ 2 := by
    rw [mul_comm, Real.rpow_mul hδ.le]; exact Real.rpow_two d
  rw [hdd]
  by_cases hs : d ^ 2 * r < 1
  · calc q ≤ 1 := hq
      _ ≤ Real.exp (c / 2) * Real.exp (-(c * d ^ 2 * r / 2)) := by
          rw [← Real.exp_add]; apply Real.one_le_exp
          nlinarith [mul_le_mul_of_nonneg_left hs.le hc.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hs
    let x := Real.sqrt r
    have hx : 1 ≤ x := Real.one_le_sqrt.mpr hr
    have hxx : x ^ 2 = r := Real.sq_sqrt hr0.le
    -- d r is at least the square root of r
    have hdx : x ≤ d * r := by
      have e : 1 ≤ d * x := by
        by_contra hn; push Not at hn
        have : (d * x) ^ 2 < 1 := by
          have h0 : 0 ≤ d * x := by positivity
          nlinarith
        rw [mul_pow, hxx] at this; linarith
      calc x = 1 * x := (one_mul x).symm
        _ ≤ d * x * x := mul_le_mul_of_nonneg_right e (zero_le_one.trans hx)
        _ = d * r := by rw [← hxx]; ring
    have hp : (2 + r) ^ A ≤ 3 ^ A * (M * Real.exp (c / 2 * x)) := by
      calc (2 + r) ^ A ≤ (3 * r) ^ A :=
            Real.rpow_le_rpow (by positivity) (by linarith) hA.le
        _ = 3 ^ A * x ^ (2 * A) := by
            rw [Real.mul_rpow (by norm_num) hr0.le, Real.rpow_mul (zero_le_one.trans hx),
              Real.rpow_two, hxx]
        _ ≤ _ := mul_le_mul_of_nonneg_left (h x hx) (by positivity)
    calc q ≤ K * (2 + r) ^ A * Real.exp (-(c * d * r)) := h1
      _ ≤ K * (3 ^ A * (M * Real.exp (c / 2 * x))) * Real.exp (-(c * d * r)) := by gcongr
      _ = K * 3 ^ A * M * Real.exp (c / 2 * x - c * d * r) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ K * 3 ^ A * M * Real.exp (-(c * d ^ 2 * r / 2)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have e1 := mul_le_mul_of_nonneg_left hdx (show 0 ≤ c / 2 by positivity)
          have e2 : d ^ 2 * r ≤ d * r := by
            refine mul_le_mul_of_nonneg_right ?_ hr0.le
            nlinarith
          have e3 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ c / 2 by positivity)
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end TetrominoDeposition.Mix.LocalMotion
