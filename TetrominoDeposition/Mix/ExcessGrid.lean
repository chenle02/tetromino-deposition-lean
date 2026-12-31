/-
Le Chen. Proof: from the mean overrun of the tilted maximum to the event
of E:mix-n-39-2, by a grid of starts, the exchange of paths and the flat oscillation E:mix-9.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ExcessJoin
public import TetrominoDeposition.Mix.ProfileTarget
public import TetrominoDeposition.Cell.PhysicalExcess.GridMesh
public import TetrominoDeposition.Cell.PhysicalExcess.GridSignal
import TetrominoDeposition.Cell.PhysicalExcess.Transfer
import TetrominoDeposition.Ages.SpeedInputSpread
import TetrominoDeposition.Ages.SlabCut
import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Excess

open Graphical Cell
open Ages (Diagram)

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {e t b u M D ξ O δ : ℝ}

/-- The event at a good record is one of the physical events of the fixed-fraction chapter. -/
lemma excess_sub (he : 0 ≤ e) (ht : 0 ≤ t) (hb : 0 < b) (z : ℝ) :
    ∀ᵐ ω ∂X.law, ω ∈ excessOn X e t b M D ξ z → ω ∈ physicalExcessSet X.N X.B (flatSpeed X) b
      (X.physical e) (X.physical t) z (M / X.d) D ξ := by
  filter_upwards [search_event X.clocks.1] with ω hω
  rintro ⟨x, y, q, hq, hy, hM, hx⟩
  obtain ⟨cs, k, hcs, hk⟩ := score_path hω.1 he ht hq
  have hd := X.d_pos
  refine ⟨x, y, k, ⟨cs, ?_⟩, hy, ?_, (lt_div_iff₀ (by positivity)).2 hx⟩
  · rw [← X.physical_add he ht]
    exact hcs
  · have h₁ : q - t * X.speed 0 = X.d * (k - (X.physical t : ℝ) * flatSpeed X) := by
      rw [hk, physical_coe X ht, alpha_eq, Diagram.speed, zero_div, flatSpeed]
      field_simp
      ring
    rw [h₁] at hM
    rw [le_div_iff₀ hb]
    refine le_of_mul_le_mul_left ?_ hd
    calc X.d * (-(M / X.d) * b) = -(M * b) := by field_simp
      _ ≤ _ := hM

/-- The flat oscillation in physical units. -/
lemma flat_osc
    (h : ∀ (n : ℕ) (y : ℤ), 1 ≤ n →
      Integrable (fun ω => Gaussian.oscillation n y (fun i => X.score 0 t 0 i ω)) X.law ∧
      ∫ ω, Gaussian.oscillation n y (fun i => X.score 0 t 0 i ω) ∂X.law ≤ O * Real.sqrt n)
    (n : ℕ) (hn : 1 ≤ n) (j : ℤ) :
    Endgame.Moment X.law (fun ω => Gaussian.oscillation n j
      (PhysicalExcess.gridFlat X.N X.B (X.physical t) ω)) 1 (O / X.d) (Real.sqrt n) := by
  have hd := X.d_pos
  have he (ω : S) : Gaussian.oscillation n j (PhysicalExcess.gridFlat X.N X.B (X.physical t) ω) =
      Gaussian.oscillation n j (fun i => X.score 0 t 0 i ω) / X.d := by
    rw [eq_div_iff hd.ne', Gaussian.oscillation, Gaussian.oscillation, Finset.sup'_mul₀ hd.le]
    refine Finset.sup'_congr _ rfl fun i _ => ?_
    rw [Ages.SpeedInputProof.score_eq, Ages.SpeedInputProof.score_eq, zero_div,
      sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos hd, mul_comm]
    rfl
  have h0 (ω : S) : 0 ≤ Gaussian.oscillation n j (fun i => X.score 0 t 0 i ω) / X.d :=
    div_nonneg (SpatialOscillation.osc_pos _ _ _) hd.le
  obtain ⟨hi, hm⟩ := h n j hn
  simp only [Endgame.Moment, he, Real.rpow_one, abs_of_nonneg (h0 _)]
  refine ⟨(hi.div_const _).aemeasurable, hi.div_const _, ?_⟩
  rw [integral_div, div_mul_eq_mul_div]
  gcongr

/-- E:mix-n-39-2 from a small overrun at a large slope. The interval and the centre are free. -/
theorem excess_prob (he : 0 ≤ e) (ht : 0 ≤ t) (hb : 1 ≤ b) (hu : 0 < u) (hξ : 0 < ξ) (hO : 0 < O)
    (hM : M ≤ ξ / 4 * (u * b)) (hOu : O * Real.sqrt (ξ / 4 + 1) ≤ δ * (u * b))
    (h : ∀ (n : ℕ) (y : ℤ), 1 ≤ n →
      Integrable (fun ω => Gaussian.oscillation n y (fun i => X.score 0 t 0 i ω)) X.law ∧
      ∫ ω, Gaussian.oscillation n y (fun i => X.score 0 t 0 i ω) ∂X.law ≤ O * Real.sqrt n)
    (hover : overrun X u b t ≤ δ) (z : ℝ) :
    ξ / 2 * X.law.real (excessOn X e t b M D ξ z) ≤
      PhysicalExcess.gridCount D ξ * (2 * δ) := by
  have := X.prob
  have hd := X.d_pos
  have hb0 := one_pos.trans_le hb
  have hud : 0 < u / X.d := div_pos hu hd
  let j := PhysicalExcess.rightSite z D ξ b
  let F := fun k =>
    PhysicalExcess.gridSignal X.N X.B (flatSpeed X) (u / X.d) b ξ (X.physical t) (j k)
  let I := Finset.range (PhysicalExcess.gridCount D ξ)
  let E := physicalExcessSet X.N X.B (flatSpeed X) b 0 (X.physical t) z (M / X.d) D ξ
  have h₁ : X.law.real (excessOn X e t b M D ξ z) ≤ X.law.real E := by
    rw [← (PhysicalExcess.transfer (w := X.physical e) X.clocks X.clocks hb0).2]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (excess_sub he ht hb0 z))
  have hl : M / X.d ≤ ξ / 4 * (u / X.d * b) := by
    calc M / X.d ≤ ξ / 4 * (u * b) / X.d := by gcongr
      _ = _ := by ring
  have hc : O / X.d * Real.sqrt (ξ / 4 + 1) ≤ δ * (u / X.d * b) := by
    calc O / X.d * Real.sqrt (ξ / 4 + 1) = O * Real.sqrt (ξ / 4 + 1) / X.d := by ring
      _ ≤ δ * (u * b) / X.d := by gcongr
      _ = _ := by ring
  have h₂ : X.law.real E ≤ X.law.real (⋃ k ∈ I, {ω | ξ / 2 ≤ F k ω}) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [search_event X.clocks.1] with ω hω hE
    obtain ⟨k, hk, hj⟩ := PhysicalExcess.grid_detect hω.1 hb0 hud hξ hl hE
    exact mem_iUnion₂.2 ⟨k, hk, hj⟩
  have hn (k : ℕ) (ω : S) : 0 ≤ F k ω := by
    unfold F PhysicalExcess.gridSignal
    exact add_nonneg (le_max_right _ _) (by positivity)
  rw [overrun, tilt_eq X ht] at hover
  calc _ ≤ ξ / 2 * ∑ k ∈ I, X.law.real {ω | ξ / 2 ≤ F k ω} := by
        gcongr
        exact h₁.trans (h₂.trans (measureReal_biUnion_finset_le _ _))
    _ ≤ ∑ _k ∈ I, 2 * δ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        obtain ⟨hi, hmom⟩ := PhysicalExcess.grid_signal_moment X.clocks hξ hb hud
          (div_pos hO hd) hc (flat_osc h) hover (j k)
        exact (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (hn k)) hi
          (ξ / 2)).trans hmom
    _ = _ := by simp [I, nsmul_eq_mul]

end TetrominoDeposition.Mix.Excess
