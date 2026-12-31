/-
Le Chen. The upper bound E:power-upper at every fraction 0 ≤ α ≤ 1, from
the fourth moment of the sticky scores and the bound up to the physical time 1/α. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Mix.Strict
public import TetrominoDeposition.Mix.StartBandTarget
import TetrominoDeposition.Ages.SpeedInputSpread
import TetrominoDeposition.Cell.FlatScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix

open Ages

universe v

/-- The height in terms of the sticky score of age α t. -/
lemma height_score {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) {H : Ω → ℤ → ℝ≥0 → ℕ}
    (hH : FlatSolution X.law X.N X.B H) (t : ℝ≥0) :
    ∀ᵐ ω ∂X.law, X.score 0 (X.α * t) 0 0 ω = X.d * (H ω 0 t : ℝ) - X.drift * (X.α * t) := by
  have ht : X.physical ((X.α : ℝ) * t) = t := by
    change (((X.α : ℝ) * t) / (X.α : ℝ)).toNNReal = t
    rw [mul_div_cancel_left₀ _ X.pos.ne', Real.toNNReal_coe]
  filter_upwards [Cell.flat_score X.clocks hH] with ω hω
  rw [SpeedInputProof.score_eq, ht, zero_div, hω 0 t]

/-- At α t ≥ 1 the height is square integrable and its variance has the saved power. -/
lemma late_variance {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) {H : Ω → ℤ → ℝ≥0 → ℕ}
    (hH : FlatSolution X.law X.N X.B H) {t : ℝ≥0} {γ C : ℝ} (h1 : 1 ≤ (X.α : ℝ) * t)
    (hm : MemLp (fun ω => X.score 0 (X.α * t) 0 0 ω - X.α * t * X.speed 0) 4 X.law)
    (hn : (eLpNorm (fun ω => X.score 0 (X.α * t) 0 0 ω - X.α * t * X.speed 0) 4 X.law).toReal ≤
      C * ((X.α : ℝ) * t) ^ (1/2 - γ : ℝ)) :
    MemLp (fun ω => (H ω 0 t : ℝ)) 2 X.law ∧
      variance (fun ω => (H ω 0 t : ℝ)) X.law ≤ C ^ 2 * t * ((X.α : ℝ) * t) ^ (-(2 * γ)) := by
  have hα := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 hα
  have hsq : X.d ^ 2 = X.α := Real.sq_sqrt hα.le
  have h0 : 0 < (X.α : ℝ) * t := by linarith
  set F := fun ω => X.score 0 (X.α * t) 0 0 ω - X.α * t * X.speed 0 with hF
  set m := X.drift * (X.α * t) + X.α * t * X.speed 0 with hmd
  have e : (fun ω => (H ω 0 t : ℝ)) =ᵐ[X.law] fun ω => X.d⁻¹ * (F ω + m) := by
    filter_upwards [height_score X hH t] with ω hω
    rw [hF, hmd]; dsimp only; rw [hω]; field_simp; ring
  have h2 : MemLp F 2 X.law := hm.mono_exponent (by norm_num)
  refine ⟨(memLp_congr_ae e).2 ((h2.add (memLp_const m)).const_mul X.d⁻¹), ?_⟩
  have hv : variance F X.law ≤ (C * ((X.α : ℝ) * t) ^ (1/2 - γ : ℝ)) ^ 2 :=
    (variance_le_expectation_sq h2.aestronglyMeasurable).trans (second_le (by norm_num) hm hn)
  rw [variance_congr e, variance_const_mul, variance_add_const h2.aestronglyMeasurable, inv_pow,
    hsq, inv_mul_le_iff₀ hα]
  refine hv.trans_eq ?_
  have p : (((X.α : ℝ) * t) ^ (1/2 - γ : ℝ)) ^ 2 = X.α * t * ((X.α : ℝ) * t) ^ (-(2 * γ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    nth_rewrite 2 [← Real.rpow_one ((X.α : ℝ) * t)]
    rw [← Real.rpow_add h0]; congr 1; push_cast; ring
  rw [mul_pow, p]; ring

/-- **Unit F4, statement D**, from statement C and `StartBand` of F0b. -/
theorem upper_of (hs : UniformSaving.{v}) (hb : StartBand.{v}) : PowerUpper.{v} := by
  obtain ⟨U, γ, C, hU, h0, h1, hC, h⟩ := hs
  have hE : 0 < Real.exp 2 - 1 := by linarith [Real.add_one_le_exp (2:ℝ)]
  refine ⟨2 * C ^ 2 + (Real.exp 2 - 1), γ, by positivity, h0, ?_⟩
  intro α Ω _ P _ N B hm H hH t
  have ha : 0 ≤ (α : ℝ) := α.2.1
  have hs0 : 0 ≤ (α : ℝ) * t := mul_nonneg ha t.coe_nonneg
  have ht0 : (0:ℝ) ≤ t := t.coe_nonneg
  have hg : 0 ≤ 2 * γ := by linarith
  have hD : 0 < (1 + (α : ℝ) * t) ^ (2 * γ) := Real.rpow_pos_of_pos (by linarith) _
  -- two raised to a power at most one
  have h2 : (2:ℝ) ^ (2 * γ) ≤ 2 := by
    calc (2:ℝ) ^ (2 * γ) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
  rcases le_or_gt ((α : ℝ) * t) 1 with hle | hlt
  · obtain ⟨m, -, u⟩ := hb α Ω P N B hm H hH t hle
    refine ⟨m, u.trans ?_⟩
    rw [le_div_iff₀ hD]
    have h3 : (1 + (α : ℝ) * t) ^ (2 * γ) ≤ 2 :=
      (Real.rpow_le_rpow (by linarith) (by linarith) hg).trans h2
    calc (Real.exp 2 - 1) / 2 * t * (1 + (α : ℝ) * t) ^ (2 * γ)
        ≤ (Real.exp 2 - 1) / 2 * t * 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) ht0]
  · have hα : 0 < (α : ℝ) := by
      rcases ha.eq_or_lt with e | e
      · rw [← e, zero_mul] at hlt; linarith
      · exact e
    let X : Diagram Ω := ⟨α, hα, P, inferInstance, N, B, hm⟩
    obtain ⟨k, n⟩ := h Ω X (α * t) hlt.le 0 (by simpa using hU.le) 0
    obtain ⟨m, u⟩ := late_variance X hH hlt.le k n
    refine ⟨m, u.trans ?_⟩
    change C ^ 2 * t * ((α : ℝ) * t) ^ (-(2 * γ)) ≤ _
    have hp : 0 < (α : ℝ) * t := by linarith
    have hq : 0 < ((α : ℝ) * t) ^ (2 * γ) := Real.rpow_pos_of_pos hp _
    rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, div_le_div_iff₀ hq hD]
    have h3 : (1 + (α : ℝ) * t) ^ (2 * γ) ≤ 2 * ((α : ℝ) * t) ^ (2 * γ) :=
      calc (1 + (α : ℝ) * t) ^ (2 * γ) ≤ (2 * ((α : ℝ) * t)) ^ (2 * γ) :=
            Real.rpow_le_rpow (by linarith) (by linarith) hg
        _ = 2 ^ (2 * γ) * ((α : ℝ) * t) ^ (2 * γ) := Real.mul_rpow two_pos.le hp.le
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 hq.le
    calc C ^ 2 * t * (1 + (α : ℝ) * t) ^ (2 * γ)
        ≤ C ^ 2 * t * (2 * ((α : ℝ) * t) ^ (2 * γ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ (2 * C ^ 2 + (Real.exp 2 - 1)) * t * ((α : ℝ) * t) ^ (2 * γ) := by
        nlinarith [mul_nonneg (mul_nonneg hE.le ht0) hq.le]

end TetrominoDeposition.Mix
