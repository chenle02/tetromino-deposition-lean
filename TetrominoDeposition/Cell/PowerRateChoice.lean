/-
Le Chen. The choice of gain from the two power bounds of the rate: a statement about real
functions. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerRateTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

open Rate

/-- If doubling always cost more than eight times on [y⁴, y], halving y down to
y⁴ would make the rate smaller than its quadratic lower bound. The exponent σ
is not used: the upper bound enters only through I y ≤ C y. -/
theorem choiceFromBounds : ChoiceFromBounds := by
  intro I σ c C hσ hc hC hB
  refine ⟨min (1/2) (Real.sqrt (c / (2*C))), lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)),
    min_le_left _ _, fun y hy hy0 => ?_⟩
  have hy2 : y ≤ 1/2 := hy0.trans (min_le_left _ _)
  have hys : y^2 ≤ c / (2*C) := by
    have h := hy0.trans (min_le_right _ _)
    calc y^2 ≤ (Real.sqrt (c / (2*C)))^2 := pow_le_pow_left₀ hy.le h 2
      _ = c / (2*C) := Real.sq_sqrt (by positivity)
  by_contra hno
  push Not at hno
  -- the cost falls by a factor eight at each halving that stays above y⁴
  have chain : ∀ j : ℕ, y^4 ≤ y / 2^j → 8^j * I (y / 2^j) ≤ I y := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hp : (0:ℝ) < 2^j := by positivity
      have hle : y / 2^(j+1) ≤ y / 2^j :=
        div_le_div_of_nonneg_left hy.le hp (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
      have h1 := ih (hj.trans hle)
      have h2 := hno (y / 2^(j+1)) hj
        (hle.trans (div_le_self hy.le (one_le_pow₀ (by norm_num))))
      have he : 2 * (y / 2^(j+1)) = y / 2^j := by rw [pow_succ]; field_simp
      rw [he] at h2
      calc (8:ℝ)^(j+1) * I (y / 2^(j+1)) = 8^j * (8 * I (y / 2^(j+1))) := by rw [pow_succ]; ring
        _ ≤ 8^j * I (y / 2^j) := mul_le_mul_of_nonneg_left h2.le (by positivity)
        _ ≤ I y := h1
  -- the last halving above y⁴
  have hex : ∃ j : ℕ, y / 2^(j+1) < y^4 := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (y / y^4) (by norm_num : (1:ℝ) < 2)
    refine ⟨j, ?_⟩
    have hp : (0:ℝ) < 2^(j+1) := by positivity
    rw [div_lt_iff₀ hp]
    have h4 : (0:ℝ) < y^4 := by positivity
    have := (div_lt_iff₀ h4).mp hj
    calc y < 2^j * y^4 := this
      _ ≤ y^4 * (2 * 2^j) := by
        nlinarith [mul_pos (pow_pos (show (0:ℝ) < 2 by norm_num) j) h4]
      _ = y^4 * 2^(j+1) := by ring
  classical
  let j := Nat.find hex
  have hj1 : y / 2^(j+1) < y^4 := Nat.find_spec hex
  have hj0 : y^4 ≤ y / 2^j := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, pow_zero, div_one]
      calc y^4 = y * y^3 := by ring
        _ ≤ y * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hy.le (by linarith)) hy.le
        _ = y := mul_one y
    · have hm := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have he : Nat.find hex - 1 + 1 = j := Nat.sub_add_cancel hpos
      rw [he] at hm
      exact not_lt.mp hm
  set p : ℝ := 2^j with hp
  have hp0 : 0 < p := by positivity
  have h8 : (8:ℝ)^j = p^3 := by rw [hp, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hb0 : 0 < y / p := div_pos hy hp0
  have hb1 : y / p ≤ 1 := (div_le_self hy.le (one_le_pow₀ (by norm_num))).trans (by linarith)
  have hlow := (hB (y / p) hb0 hb1).1
  have hup : I y ≤ C * y := by
    refine ((hB y hy (by linarith)).2).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    calc y^(1+σ) ≤ y^(1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hy (by linarith) (by linarith)
      _ = y := Real.rpow_one y
  have hch := chain j hj0
  rw [h8] at hch
  -- p c y ≤ C
  have hpc : p * c * y ≤ C := by
    have h1 : p^3 * (c * (y / p)^2) ≤ C * y :=
      (mul_le_mul_of_nonneg_left hlow (by positivity)).trans (hch.trans hup)
    have h2 : p^3 * (c * (y / p)^2) = (p * c * y) * y := by field_simp
    rw [h2] at h1
    exact le_of_mul_le_mul_right h1 hy
  -- 1 < 2 y³ p
  have hbig : 1 < 2 * y^3 * p := by
    have h1 : y < y^4 * (2 * p) := by
      have h0 := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^(j+1))).mp hj1
      calc y < y^4 * 2^(j+1) := h0
        _ = y^4 * (2 * p) := by rw [hp]; ring
    have h2 : y * 1 < y * (2 * y^3 * p) := by nlinarith
    exact lt_of_mul_lt_mul_left h2 hy.le
  -- contradiction with y² ≤ c / (2C)
  have h3 : c < 2 * C * y^2 := by
    have : c * y * 1 < c * y * (2 * y^3 * p) := mul_lt_mul_of_pos_left hbig (by positivity)
    have h4 : c * y * (2 * y^3 * p) = (p * c * y) * (2 * y^3) := by ring
    have h5 : (p * c * y) * (2 * y^3) ≤ C * (2 * y^3) :=
      mul_le_mul_of_nonneg_right hpc (by positivity)
    have h6 : c * y < 2 * C * y^2 * y := by nlinarith
    exact lt_of_mul_lt_mul_right h6 hy.le
  have h7 : 2 * C * y^2 ≤ c := by
    have := mul_le_mul_of_nonneg_left hys (by positivity : (0:ℝ) ≤ 2 * C)
    rwa [mul_div_cancel₀ c (by positivity : (2 * C) ≠ 0)] at this
  linarith

/-- The rate is determined on [0,∞) by `RateBasics`, as soon as one clock space
exists: at 0 by the normalization, at b > 0 as the limit of the costs. -/
theorem rate_unique.{u} {α : unitInterval} {I J : ℝ → ℝ} (hI : RateBasics.{u} α I)
    (hJ : RateBasics.{u} α J) {Ω : Type u} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (N : Ω → Graphical.Counts) (B : Ω → Bits)
    (h : MarkedClocks α P N B) {b : ℝ} (hb : 0 ≤ b) : I b = J b := by
  rcases hb.eq_or_lt with rfl | hpos
  · rw [hI.2.1, hJ.2.1]
  · exact tendsto_nhds_unique (hI.1 Ω P N B h b hpos).2.2 (hJ.1 Ω P N B h b hpos).2.2

end TetrominoDeposition.Cell
