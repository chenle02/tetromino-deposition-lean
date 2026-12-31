/-
Le Chen. Moment and maximizing start clauses. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalWinners
public import TetrominoDeposition.Endgame.LocalLayer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}

lemma gain_moments (hc : MarkedClocks α P D.N D.A) (hA : 1 ≤ A)
    (hsafe : SafeCost P D μ A) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      ∀ s : Time, s ≤ 2 * (t:Time) → ∀ y : ℤ,
        Moment (P.prod μ) (D.gain s y) q C (D.B t) := by
  have hq' := zero_lt_one.trans_le hq
  obtain ⟨C,hC,ht⟩ := hsafe (2*q) (by positivity)
  have hb := zero_lt_one.trans_le (band_one A)
  refine ⟨2*(C+1)*(band A)^q,by positivity,?_⟩
  filter_upwards [ht] with t h s hs y
  have hp := zero_lt_one.trans_le h.1.1
  have hm := power_moment (gain_meas hc s y).aemeasurable hq' hC (mul_pos hb hp)
    (fun z hz => le_trans (measureReal_mono (s₂ := {w | ¬ Safe D A t s y z w}) fun _ hu hw =>
      (not_lt_of_ge (gain_norm hA h.1 hz hw)) hu) (h.2 s hs y z hz))
  refine ⟨hm.1,hm.2.1,hm.2.2.trans_eq ?_⟩
  rw [Real.mul_rpow hb.le hp.le, ← mul_assoc (2*(C+1))]

lemma start_tail (hA : 1 ≤ A) (hsafe : SafeCost P D μ A) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ s : Time, s ≤ 2 * (t:Time) →
      ∀ (y : ℤ) (m : ℝ), 1 ≤ m →
        (P.prod μ).real (D.exits .start s y (m * D.width t)) ≤ C * m ^ (-M) := by
  obtain ⟨C,hC,ht⟩ := hsafe M hM
  let K := 2*band A
  have hk : 0 < K := mul_pos (by norm_num) (zero_lt_one.trans_le (band_one A))
  refine ⟨(C+1)*K^M,by positivity,?_⟩
  filter_upwards [ht] with t h s hs y m hm
  have hm' := zero_lt_one.trans_le hm
  rw [mul_assoc,← div_power hm' hk]
  by_cases hz : 1 ≤ m/K
  · refine (le_trans (measureReal_mono ?_) (h.2 s hs y _ hz)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact fun _ he hw => start_stays hA h.1 hz hw (mul_div_cancel₀ _ hk.ne').le he
  · refine (real_one _ _).trans (one_le_mul_of_one_le_of_one_le (by linarith) ?_)
    rw [Real.rpow_neg (by positivity)]
    exact (one_le_inv₀ (by positivity)).mpr
      (Real.rpow_le_one (by positivity) (le_of_not_ge hz) hM.le)

end TetrominoDeposition.Endgame
