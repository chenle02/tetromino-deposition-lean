/-
Le Chen. The bias at two durations. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JoinDeficitTarget
public import TetrominoDeposition.Cell.RampSetup

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace JoinDeficit

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}
  {g : ℝ → ℝ} {h : TailParameters} {T d s L : Time}
  {a u ν e θ C J A B D S X η q : ℝ}

lemma small_slack (hJ : 1 ≤ J) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/8 ∧ θ*(1+2*J) ≤ 1/200 := by
  have hp : 0 < 1+2*J := by linarith
  refine ⟨(1/200)/(1+2*J),by positivity,(div_le_iff₀ hp).mpr (by linarith),?_⟩
  rw [div_mul_cancel₀ _ hp.ne']

lemma small_fraction (hC : 1 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ C*η^((1:ℝ)/4) ≤ 1/200 := by
  have hp := zero_lt_one.trans_le hC
  let t := (1/200)/C
  have ht : 0 < t := by unfold t; positivity
  have hm : t ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨t^4,by positivity,?_,?_⟩
  · exact (pow_le_of_le_one ht.le (by linarith) (by decide : (4:ℕ) ≠ 0)).trans hm
  rw [← Real.rpow_natCast_mul ht.le,show ((4:ℕ):ℝ)*(1/4) = 1 by norm_num,
    Real.rpow_one]
  exact (mul_div_cancel₀ _ hp.ne').le

lemma budget (hD : 1 ≤ D) :
    ∀ᶠ H : ℕ in atTop, 204000 ≤ (H:ℝ) ∧ D * ((base H)⁻¹)^4 ≤ 1/200 := by
  have high : ∀ᶠ H : ℕ in atTop, 204000 ≤ (H:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [high,tendsto_natCast_atTop_atTop.eventually (base_eventually (200*D))]
    with H hh hb
  have h₁ : 1 ≤ base H := by linarith
  have hp := zero_lt_one.trans_le h₁
  refine ⟨hh,?_⟩
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos hp _)]
  linarith only [hb,show base H ≤ base H ^ 4 from le_self_pow₀ h₁ (by decide)]

end JoinDeficit

end TetrominoDeposition.Cell
