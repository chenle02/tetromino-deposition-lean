/-
Le Chen. Bias and gradient moments on the sticky clock, uniform at a fixed fraction. Book,
Chapter 14 (E:power-bias, E:power-gradient).
-/
module

public import TetrominoDeposition.Ages.SpeedInputSpread
public import TetrominoDeposition.Ages.BandCurvature
public import TetrominoDeposition.Speed.BiasFromDeficit
public import TetrominoDeposition.Speed.GradientMoment
public import TetrominoDeposition.Speed.AgeContraction
public import TetrominoDeposition.Speed.LipschitzFromReach
public import TetrominoDeposition.Speed.ShortLimit
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.CellAgesProof

open Graphical Cell

universe v

lemma one_le_log {T : ℝ} (hT : 1 ≤ T) : 1 ≤ Real.log (2+T) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- The straight mean on the sticky clock in physical units. -/
lemma mean_eq {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) (T u : ℝ) :
    X.mean T u = X.d * (∫ ω, scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0
      (X.physical T) ω ∂X.law) - X.drift * T := by
  have hd := SpeedInputProof.d_pos' X
  let Z : Ω → ℝ := scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 (X.physical T)
  have e : ∀ ω, X.score 0 T u 0 ω = X.d * Z ω - X.drift * T := SpeedInputProof.score_eq X T u 0
  have hi : Integrable Z X.law := by
    refine (((SpeedInputProof.score_int X 0 T u 0).add
      (integrable_const (X.drift * T))).const_mul X.d⁻¹).congr
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, e]
    field_simp
    ring
  simp only [Diagram.mean, e]
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]

/-- E:power-bias on the sticky clock. -/
lemma sticky_bias {α : unitInterval} (hα : 0 < (α : ℝ)) :
    ∃ Cb : ℝ, 0 < Cb ∧ AtFraction.{v} α fun X => ∀ u : ℝ, |u| ≤ 1/4 → ∀ T : ℝ, 1 ≤ T →
      T * X.speed u - X.mean T u ≤ Cb * Real.sqrt (T * Real.log (2+T)) := by
  set q := Real.sqrt (α:ℝ) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hα
  have hqq : q * q = α := Real.mul_self_sqrt hα.le
  obtain ⟨C, hC, h⟩ := Speed.powerBias.{v} α hα (1/4/q) (by positivity)
  have hK0 : 0 ≤ Real.log (1/(α:ℝ)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith [α.2.2])
  set K := (1 + Real.log (1/(α:ℝ)))/α with hK
  have hKp : 0 < K := by positivity
  refine ⟨q * (C * Real.sqrt K), by positivity, fun Ω _ X hX u hu T hT => ?_⟩
  have hXd : X.d = q := by simp only [Diagram.d, hX, hq]
  have hT0 : 0 < T := by linarith
  have ht : (X.physical T : ℝ) = T/(α:ℝ) := by rw [Speed.physical_coe X hT0.le, hX]
  have hTα : T ≤ T/(α:ℝ) := by rw [le_div_iff₀ hα]; nlinarith [α.2.2]
  have h1 := (h Ω X.law X.N X.B (hX ▸ X.clocks) (u/q)
    (by rw [abs_div, abs_of_pos hq0]; gcongr) (X.physical T)
    (by rw [← NNReal.coe_le_coe, NNReal.coe_one, ht]; linarith)).2
  rw [ht] at h1
  have hl := one_le_log hT
  have hlog : Real.log (2 + T/(α:ℝ)) ≤ (1 + Real.log (1/(α:ℝ))) * Real.log (2+T) := by
    have a1 : 2 + T/(α:ℝ) ≤ (1/(α:ℝ)) * (2+T) := by
      have e : (1/(α:ℝ)) * (2+T) = 2/(α:ℝ) + T/(α:ℝ) := by ring
      have : 2 ≤ 2/(α:ℝ) := by rw [le_div_iff₀ hα]; linarith [α.2.2]
      linarith
    have a2 := Real.log_le_log (by positivity) a1
    rw [Real.log_mul (by positivity) (by positivity)] at a2
    nlinarith
  have hsq : Real.sqrt (T/(α:ℝ) * Real.log (2 + T/(α:ℝ))) ≤
      Real.sqrt K * Real.sqrt (T * Real.log (2+T)) := by
    rw [← Real.sqrt_mul hKp.le]
    refine Real.sqrt_le_sqrt ?_
    calc T/(α:ℝ) * Real.log (2 + T/(α:ℝ))
        ≤ T/(α:ℝ) * ((1 + Real.log (1/(α:ℝ))) * Real.log (2+T)) := by gcongr
      _ = K * (T * Real.log (2+T)) := by rw [hK]; ring
  rw [mean_eq, Diagram.speed, hXd]
  have e : ∀ v m : ℝ, T * (v/q - X.drift) - (q*m - X.drift*T) = q * (T/(α:ℝ)*v - m) :=
    fun v m => by rw [← hqq]; field_simp; ring
  rw [e]
  calc _ ≤ q * (C * (Real.sqrt K * Real.sqrt (T * Real.log (2+T)))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hq0.le
        gcongr
    _ = _ := by ring

/-- The first gradient moment and the contraction, at a common constant. -/
lemma gradient_input (α : unitInterval) :
    ∃ H : ℝ, 0 < H ∧ AtFraction.{v} α fun X => X.GradientInput (1/4) H := by
  obtain ⟨G, hG0, hG⟩ : ∃ G : ℝ, 0 ≤ G ∧ AtFraction.{v} α fun X => X.speed 0 ≤ G := by
    by_cases hex : ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (X : Diagram Ω), X.α = α
    · obtain ⟨Ω₀, _, X₀, hX₀⟩ := hex
      refine ⟨|X₀.speed 0|, abs_nonneg _, fun Ω _ X hX => ?_⟩
      change X.speed 0 ≤ _
      rw [Diagram.speed_same X X₀ (hX.trans hX₀.symm)]
      exact le_abs_self _
    · exact ⟨0, le_rfl, fun Ω _ X hX => (hex ⟨Ω, _, X, hX⟩).elim⟩
  refine ⟨4*G+2, by positivity, fun Ω _ X hX u hu => ⟨fun t ht => ?_, fun T hT t ht s hs => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := Speed.gradientMoment.{v} Ω X u t ht
    have h3 := (abs_le.1 (Speed.speedLipschitz.{v} Ω X u 0)).2
    rw [sub_zero] at h3
    have h4 : X.speed 0 ≤ G := hG Ω X hX
    exact ⟨h1, h2.trans (by linarith)⟩
  · exact (Speed.ageContraction.{v} Ω X u T t s hT ht hs).2.2

end TetrominoDeposition.Ages.CellAgesProof
