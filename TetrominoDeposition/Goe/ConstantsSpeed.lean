/-
Le Chen. For the constants of T:goe-flat: the common velocity is the speed from a line, the
gain κ(p) = v(p) - v(0) is quadratic near zero, and the cube of the scale is of order t. Book,
Chapter 18. The quadratic gain is Clause 4 of T:mix-order at one fraction.
-/
module

public import TetrominoDeposition.Goe.ConstantsTarget
public import TetrominoDeposition.Mix.MixOrder
public import TetrominoDeposition.Mix.Models
public import TetrominoDeposition.Mix.SpeedBridge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

open Graphical Cell

universe u

variable {α : unitInterval} {v B : ℝ → ℝ}

/-- The common velocity is the limit of the mean height per unit time from every line. -/
theorem physicalSpeed_of (hα : 0 < (α : ℝ)) (hv : CommonVelocityOn.{u} α v) :
    Mix.PhysicalSpeed.{u} α v := by
  intro z S _ P _ N B hm H hH
  have e (t : ℝ≥0) : (fun ω => H ω 0 t) =ᵐ[P] scoreFromZero N (marks ∘ B) .output z 0 t :=
    (Mix.SpeedBridge.line_score hm hH).mono fun ω h => h t
  have I (t : ℝ≥0) : Integrable (scoreFromZero N (marks ∘ B) .output z 0 t) P :=
    ((scoreLaws.2.2 (cellLaw α) S P N (marks ∘ B) (cell_inputs hm)).2
      0 (initialWindow t) .output z).1
  refine ⟨fun t => (I t).congr (e t).symm, ?_⟩
  have l := ((commonVelocity (cellLaw α) (cell_interacts hα) S P N (marks ∘ B)
    (cell_inputs hm)).2.1 .output z 0).2
  rw [hv S P N B hm] at l
  refine l.congr fun t => ?_
  unfold meanRatio
  rw [integral_congr_ae (e t)]

/-- The speed is determined by the fraction. -/
theorem physicalSpeed_unique {w : ℝ → ℝ} (hv : Mix.PhysicalSpeed.{u} α v)
    (hw : Mix.PhysicalSpeed.{u} α w) : v = w := by
  funext z
  obtain ⟨S, _, P, _, N, B, hm⟩ := (Mix.modelsExist.{u} α).1
  obtain ⟨H, hH, -⟩ := Mix.SpeedBridge.line_heights hm z
  exact tendsto_nhds_unique (hv z S P N B hm H hH).2 (hw z S P N B hm H hH).2

/-- κ(p) ≍ p² near zero, at one positive fraction. -/
theorem quadratic_gain (hα : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{u} α v) :
    ∃ c C p₀ : ℝ, 0 < c ∧ 0 < p₀ ∧ ∀ p : ℝ, |p| ≤ p₀ →
      c * p ^ 2 ≤ v p - v 0 ∧ v p - v 0 ≤ C * p ^ 2 := by
  obtain ⟨-, c, C, s, h, hc, -, -, hh, -, -, -, k, -⟩ := Mix.mixOrder.{u}
  obtain ⟨w, hw, k⟩ := k α hα
  obtain rfl := physicalSpeed_unique hv hw
  refine ⟨c * (α : ℝ) ^ (3 / 2 : ℝ), C * (α : ℝ) ^ (3 / 2 : ℝ), h, by positivity, hh,
    fun p hp => k p ?_⟩
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg p) (Real.sqrt_le_one.2 α.2.2)).trans hp

/-- B(t)³ ≍ t, from t κ(1/B(t)) = B(t) and the quadratic gain. -/
theorem cube_order (sp : PhysicalScaleProps v B)
    (hk : ∃ c C p₀ : ℝ, 0 < c ∧ 0 < p₀ ∧ ∀ p : ℝ, |p| ≤ p₀ →
      c * p ^ 2 ≤ v p - v 0 ∧ v p - v 0 ≤ C * p ^ 2) :
    ∃ c C t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → c * t ≤ B t ^ 3 ∧ B t ^ 3 ≤ C * t := by
  obtain ⟨c, C, p₀, hc, hp, k⟩ := hk
  obtain ⟨T, hT⟩ := eventually_atTop.1 (sp.2.2.2.1.eventually (eventually_ge_atTop (1 / p₀)))
  refine ⟨c, C, max T 1, hc, by positivity, fun t ht => ?_⟩
  have h0 : 0 < t := one_pos.trans_le ((le_max_right _ _).trans ht)
  have hB := sp.1 t h0
  have eq : t * (v (1 / B t) - v 0) = B t := sp.2.2.2.2.1 t h0
  have hs : |1 / B t| ≤ p₀ := by
    rw [abs_of_pos (by positivity)]
    exact (one_div_le hB hp).2 (hT t ((le_max_left _ _).trans ht))
  obtain ⟨a, b⟩ := k _ hs
  have a := mul_le_mul_of_nonneg_left a h0.le
  have b := mul_le_mul_of_nonneg_left b h0.le
  rw [eq] at a b
  have e (K : ℝ) : t * (K * (1 / B t) ^ 2) * B t ^ 2 = K * t := by field_simp
  have a := mul_le_mul_of_nonneg_right a (sq_nonneg (B t))
  have b := mul_le_mul_of_nonneg_right b (sq_nonneg (B t))
  rw [e, ← pow_succ'] at a b
  exact ⟨a, b⟩

end TetrominoDeposition.Goe
