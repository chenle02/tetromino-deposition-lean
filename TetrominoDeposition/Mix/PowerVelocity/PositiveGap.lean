/-
Le Chen. Unit 1 of T:power-velocity: the gap estimate at every fraction in (0,1], with
constants chosen before the fraction. The width of the horizon is `horizon_width`; the
envelope at the age A is at most b = C A^θ (1 + D_t(v)), and the gap of the speed grows with
the step. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Mix.PowerVelocity.PositiveGapWidth
public import TetrominoDeposition.Mix.PowerVelocity.Units
import TetrominoDeposition.Ages.Curvature
import TetrominoDeposition.Mix.FractionZero
import TetrominoDeposition.Mix.LogClosure
import TetrominoDeposition.Mix.Order.Scores
import TetrominoDeposition.Mix.SingleJoin
import TetrominoDeposition.Mix.SingleVarianceProof
import TetrominoDeposition.Mix.SpeedBridge

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Mix.PowerVelocity

open Ages Ages.Diagram AgesAll

universe u

/-- The mean absolute deviation of the score is that of the diagram on the same space. -/
lemma spread_fluct {α : unitInterval} {D V : ℝ≥0 → ℝ → ℝ} (h : ScoreSpread.{u} α D V)
    {S : Type u} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {G : S → ℝ≥0 → ℝ} {v : ℝ} (hG : IsScore α v P G) {X : Diagram S} (hX : X.law = P)
    (e : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, G ω s = X.score 0 s v 0 ω) (t : ℝ≥0) :
    D t v = X.fluct t v := by
  subst hX
  have e' : (fun ω => G ω t) =ᵐ[X.law] fun ω => X.score 0 t v 0 ω := e.mono fun ω h => h t
  rw [(h v S X.law G hG t).2.1, integral_congr_ae e']
  exact integral_congr_ae (e'.mono fun ω h => by simp only [h]; rfl)

/-- **Unit 1.** -/
theorem positiveGap : PositiveGap.{u} := by
  obtain ⟨a, ha, γ₀, hi, hκ⟩ := age_inputs.{u} uniformModulus uniformCurvature
  obtain ⟨cap, hcap, hh⟩ := all_horizons ha hi hκ
  obtain ⟨U, γ, Z, hU, hγ, hγ1, hZ, hf⟩ := fluct_of_saving.{u} uniformSaving
  refine ⟨min a U, lt_min ha.1 hU, fun R hR θ hθ => ?_⟩
  obtain ⟨C, c, hC, hc, hw⟩ := horizon_width hi hcap.1 hh hθ hγ hγ1 hZ hf uniformLog
  obtain ⟨-, _, _, _, _, hsp⟩ := hi
  have hR0 : 0 < R := hR.1
  refine ⟨min c (R * C), C, lt_min hc (by positivity), hC, min_le_right _ _,
    fun α hα g D V hg hD v hv A t hA ht => ?_⟩
  obtain ⟨S, _, P, _, G, hG⟩ := FractionZero.score_exists.{u} α v
  obtain ⟨X, hX, hP, e⟩ := Order.score_at hα hG
  have hvR := hv.trans hR.2
  obtain ⟨hB, hk, hlow, hcom⟩ := hw S X v (hvR.trans (min_le_left _ _))
    (hvR.trans (min_le_right _ _)) A hA
  have hb := hcom t ht
  rw [← spread_fluct hD hG hP e] at hb
  obtain rfl := SpeedBridge.score_speed_at hg X hX
  intro b h
  change A * X.curvature v h ≤ b
  set B := X.envelope v θ A
  set k := X.slope v θ cap A
  have hB0 : 0 < B := by linarith
  have hb0 : 0 < b := hB0.trans_le hb
  have hl : 0 < Real.log (2 + A) := Real.log_pos (by linarith)
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hlow
  have hh0 : 0 ≤ h := by positivity
  have hle : h ≤ k := by
    refine le_trans ?_ hlow
    exact div_le_div₀ hc.le (min_le_left _ _) (by positivity) (by gcongr)
  have hr : h / k ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hk0).2 hle⟩
  have hs := curvature_scale (hsp S X).2.1 hr v k
  rw [div_mul_cancel₀ _ hk0.ne'] at hs
  calc A * X.curvature v h ≤ A * (h / k * X.curvature v k) :=
        mul_le_mul_of_nonneg_left hs (by linarith)
    _ = h / k * (A * X.curvature v k) := by ring
    _ ≤ h / k * B := mul_le_mul_of_nonneg_left hk hr.1
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hr.2 hB0.le
    _ ≤ b := by rwa [one_mul]

end TetrominoDeposition.Mix.PowerVelocity
