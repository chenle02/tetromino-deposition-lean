/-
Le Chen. Transfer the single-site bound to each pinned output by invariance. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapRow
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram.GapRow

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap ε A : ℝ} (Y : X.GapRow ν cap)

lemma dev_measurable (n : ℕ) (i : ℤ) :
    Measurable (fun P => Y.dev n P i) := by
  have hs : Measurable (Y.S n) := (measurable_pi_apply _).div_const _
  exact (measurable_pi_apply i).sub ((hs.mul_const _).mul_const _)

lemma point_law (hA : 1 ≤ A) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      ∀ F : Profile ℝ × Ω → Profile ℝ, HasLaw F ν (ν.prod X.law) →
      (ν.prod X.law).real {z | ε*Y.B n < |Y.dev n (F z) i|} ≤ ε := by
  filter_upwards [Y.point A hA ε he] with n h
  intro i hi F hF
  have hm : MeasurableSet {P | ε*Y.B n < |Y.dev n P i|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (Y.dev_measurable n i))
  exact (hF.measureReal_eq hm).trans_le (h i hi)

lemma time_site (G : X.GapSetup ν cap) {k : ℕ} (hk : 1 ≤ (k:ℝ)) (n : ℕ) :
    ∃ i : ℤ, |(i:ℝ)| ≤ k*Y.W n ∧ (k:ℝ)/2 * Y.B n ≤ (i:ℝ)*Y.H n := by
  refine ⟨(k:ℤ)*2^(Y.level n),?_,?_⟩
  · push_cast
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Y.lower n) (Nat.cast_nonneg k)
  · push_cast
    rw [← Y.WH G n,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (G.H_pos (Y.one n)).le
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Y.upper n).le.trans_eq (mul_comm _ _)) (zero_le_one.trans hk)

end TetrominoDeposition.Ages.Diagram.GapRow
