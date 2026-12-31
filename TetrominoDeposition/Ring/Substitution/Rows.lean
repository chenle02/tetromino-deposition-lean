/-
Le Chen. Row 8B, part 2: `ScaleTable` at factors k, K gives `Crossover.table`
at factors c ≤ kμ³, C ≥ K/μ³ at the same t. Four cases: t ≤ T or T ≤ t
(the rows of ScaleTable) against t ≤ L^(3/2) or L^(3/2) ≤ t (the rows of
Crossover.table).
-/
module

public import TetrominoDeposition.Ring.Substitution.Scales

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical Crossover

namespace Substitution

variable {μ u θ m W : ℝ}

section cases

variable (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hu : 0 < u) (hθ : 0 < θ) (hm : 0 < m)
  (hW : 0 ≤ W) (hsq1 : μ * θ^2 ≤ m^2) (hsq2 : μ * m^2 ≤ θ^2)
  (hθm : μ * θ ≤ m) (hmθ : μ * m ≤ θ) (hWl : μ * u^2 ≤ W) (hWu : W * μ ≤ u^2)

include hμ hμ1 hW hWl hWu in
/-- Case t ≤ T, t ≤ L^(3/2): the column and width scale. -/
lemma near_W : near μ W (u^2) := by
  have h3 : μ^3 ≤ μ := by nlinarith [sq_nonneg μ]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg u)]
  · nlinarith [mul_le_mul_of_nonneg_left h3 hW]

include hμ hμ1 hu hm hW hWl hWu in
/-- Case t ≤ T, t ≤ L^(3/2): the mean scale. -/
lemma near_W2 : near μ (W^2 / m^2) (u^4 / m^2) := by
  have h3 : μ^3 ≤ μ^2 := by nlinarith [sq_nonneg μ]
  have lo : μ^2 * u^4 ≤ W^2 := by
    have := mul_le_mul hWl hWl (by positivity) hW
    nlinarith [this]
  have up : W^2 * μ^2 ≤ u^4 := by
    have := mul_le_mul hWu hWu (by positivity) (by positivity)
    nlinarith [this]
  constructor
  · rw [show μ^3 * (u^4 / m^2) = μ^3 * u^4 / m^2 by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ u^4)]
  · rw [show W^2 / m^2 * μ^3 = W^2 * μ^3 / m^2 by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ W^2)]

include hμ hμ1 hu hθ hm hmθ in
/-- Case T ≤ t ≤ L^(3/2): the width scale L against t^(2/3). -/
lemma near_l_u2 (hθu : θ ≤ u) (hum : u ≤ m) : near μ (m^2) (u^2) := by
  have h3 : μ^3 ≤ μ^2 := by nlinarith [sq_nonneg μ]
  have h31 : μ^3 ≤ 1 := pow_le_one₀ hμ.le hμ1
  have hu2 : u^2 ≤ m^2 := pow_le_pow_left₀ hu.le hum 2
  have hθ2 : θ^2 ≤ u^2 := pow_le_pow_left₀ hθ.le hθu 2
  have hm2 : μ^2 * m^2 ≤ θ^2 := by
    have := pow_le_pow_left₀ (by positivity) hmθ 2
    nlinarith [this]
  constructor
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ m^2)]

include hμ hu hθ hm hθm hmθ in
/-- Case T ≤ t ≤ L^(3/2): the column scale L t/T against t^(2/3). -/
lemma near_rate_u2 (hθu : θ ≤ u) (hum : u ≤ m) : near μ (m^2 * u^3 / θ^3) (u^2) := by
  have c1 := cube (by positivity) hθm
  have c2 := cube (by positivity) hmθ
  have hμθ : μ * θ ≤ u := le_trans (by nlinarith) hθu
  constructor
  · rw [le_div_iff₀ (by positivity)]
    -- μ³ u² θ³ ≤ m² u³, from μ³θ³ = (μθ)²(μθ) ≤ m² u
    have hsq := pow_le_pow_left₀ (by positivity) hθm 2
    have : (μ * θ)^2 * (μ * θ) ≤ m^2 * u :=
      mul_le_mul hsq hμθ (by positivity) (by positivity)
    nlinarith [this, mul_pow μ θ 2, sq_nonneg u, hu]
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hm3 : m^2 * u ≤ m^3 := by nlinarith [sq_nonneg m]
    nlinarith [c2, mul_pow μ m 3, hm3, mul_le_mul_of_nonneg_left hm3 (by positivity : (0:ℝ) ≤ μ^3 * u^2)]

include hμ hμ1 hu hθ hm hsq2 hθm in
/-- Case T ≤ t ≤ L^(3/2): the mean scale L t/T against t^(4/3)/L. -/
lemma near_rate_u4 (hθu : θ ≤ u) (hum : u ≤ m) :
    near μ (m^2 * u^3 / θ^3) (u^4 / m^2) := by
  have c1 := cube (by positivity) hθm
  have h4 : m^4 * μ^2 ≤ θ^4 := by
    have := mul_le_mul hsq2 hsq2 (by positivity) (by positivity)
    nlinarith [this]
  have h3 : μ^3 ≤ μ^2 := by nlinarith [sq_nonneg μ]
  have hθ4 : θ^4 ≤ u * θ^3 := by nlinarith [pow_pos hθ 3]
  constructor
  · rw [show μ^3 * (u^4 / m^2) = μ^3 * u^4 / m^2 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    -- μ³ u⁴ θ³ ≤ m² u³ m², i.e. μ³ u θ³ ≤ m⁴ (times u³)
    have : μ^3 * θ^3 * u ≤ m^3 * m := mul_le_mul (by nlinarith [mul_pow μ θ 3]) hum
      (by positivity) (by positivity)
    nlinarith [this, pow_pos hu 3]
  · rw [show m^2 * u^3 / θ^3 * μ^3 = m^2 * u^3 * μ^3 / θ^3 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : m^4 * μ^3 ≤ u * θ^3 := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ m^4)]
    nlinarith [this, pow_pos hu 3]

include hμ hu hθ hm hθm hmθ in
/-- Case T ≤ t, L^(3/2) ≤ t: L t/T against t/√L. -/
lemma near_rate_late : near μ (m^2 * u^3 / θ^3) (u^3 / m) := by
  have c1 := cube (by positivity) hθm
  have c2 := cube (by positivity) hmθ
  constructor
  · rw [show μ^3 * (u^3 / m) = μ^3 * u^3 / m by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pow μ θ 3, pow_pos hu 3, mul_le_mul_of_nonneg_left c1 (by positivity : (0:ℝ) ≤ u^3)]
  · rw [show m^2 * u^3 / θ^3 * μ^3 = m^2 * u^3 * μ^3 / θ^3 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pow μ m 3, pow_pos hu 3, mul_le_mul_of_nonneg_left c2 (by positivity : (0:ℝ) ≤ u^3)]

include hμ hμ1 hu hθ hm hsq1 hWl hWu in
/-- Case t ≤ T, L^(3/2) ≤ t: the width scale W against L. -/
lemma near_W_l (huθ : u ≤ θ) (hmu : m ≤ u) : near μ W (m^2) := by
  have h3 : μ^3 ≤ μ := by nlinarith [sq_nonneg μ]
  have hmu2 : m^2 ≤ u^2 := pow_le_pow_left₀ hm.le hmu 2
  have huθ2 : u^2 ≤ θ^2 := pow_le_pow_left₀ hu.le huθ 2
  have hμ2 : μ^2 ≤ μ := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ m^2)]
  · -- W μ³ = (Wμ) μ² ≤ u² μ² ≤ θ² μ² ≤ θ² μ ≤ m²
    have a1 : W * μ * μ^2 ≤ u^2 * μ^2 := mul_le_mul_of_nonneg_right hWu (by positivity)
    have a2 : u^2 * μ^2 ≤ θ^2 * μ^2 := mul_le_mul_of_nonneg_right huθ2 (by positivity)
    have a3 : θ^2 * μ^2 ≤ θ^2 * μ := mul_le_mul_of_nonneg_left hμ2 (by positivity)
    nlinarith [a1, a2, a3]

include hμ hμ1 hu hm hW hθm hWl hWu in
/-- Case t ≤ T, L^(3/2) ≤ t: the column scale W against t/√L. -/
lemma near_W_late (huθ : u ≤ θ) (hmu : m ≤ u) : near μ W (u^3 / m) := by
  have hμu : μ * u ≤ m := le_trans (mul_le_mul_of_nonneg_left huθ hμ.le) hθm
  have hμ2 : μ^2 ≤ μ := by nlinarith
  constructor
  · rw [show μ^3 * (u^3 / m) = μ^3 * u^3 / m by ring, div_le_iff₀ hm]
    -- μ³u³ = (μu²)(μ²u) ≤ W m
    have b1 : μ^2 * u ≤ m := le_trans (mul_le_mul_of_nonneg_right hμ2 hu.le) hμu
    have := mul_le_mul hWl b1 (by positivity) hW
    nlinarith [this]
  · rw [le_div_iff₀ hm]
    have b2 : μ^2 * m ≤ u := le_trans (by nlinarith [hm]) hmu
    have := mul_le_mul hWu b2 (by positivity) (by positivity)
    nlinarith [this]

include hμ hu hm hW hθm hWl hWu in
/-- Case t ≤ T, L^(3/2) ≤ t: the mean scale W²/L against t/√L. -/
lemma near_W2_late (huθ : u ≤ θ) (hmu : m ≤ u) : near μ (W^2 / m^2) (u^3 / m) := by
  have hμu : μ * u ≤ m := le_trans (mul_le_mul_of_nonneg_left huθ hμ.le) hθm
  have hμm : μ * m ≤ u := le_trans (by nlinarith [hm]) hmu
  have lo : μ^2 * u^4 ≤ W^2 := by
    have := mul_le_mul hWl hWl (by positivity) hW
    nlinarith [this]
  have up : W^2 * μ^2 ≤ u^4 := by
    have := mul_le_mul hWu hWu (by positivity) (by positivity)
    nlinarith [this]
  constructor
  · rw [show μ^3 * (u^3 / m) = μ^3 * u^3 / m by ring,
      div_le_div_iff₀ hm (by positivity)]
    -- μ³u³ m² ≤ W² m, from μ³u³m ≤ μ²u⁴ ≤ W²
    have : μ^3 * u^3 * m ≤ μ^2 * u^4 := by
      have := mul_le_mul_of_nonneg_left hμm (by positivity : (0:ℝ) ≤ μ^2 * u^3)
      nlinarith [this]
    nlinarith [this, lo, hm]
  · rw [show W^2 / m^2 * μ^3 = W^2 * μ^3 / m^2 by ring,
      div_le_div_iff₀ (by positivity) hm]
    -- W²μ³ m ≤ u³ m², from W²μ³ ≤ u⁴ μ ≤ u³ m
    have : u^4 * μ ≤ u^3 * m := by
      have := mul_le_mul_of_nonneg_left hμu (by positivity : (0:ℝ) ≤ u^3)
      nlinarith [this]
    have : W^2 * μ^3 ≤ u^3 * m := by nlinarith [up]
    nlinarith [this, hm]

end cases

end Substitution

end TetrominoDeposition.Ring
