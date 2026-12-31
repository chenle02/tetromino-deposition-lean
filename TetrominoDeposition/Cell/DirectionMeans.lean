module

public import TetrominoDeposition.Cell.DirectionIntegrable

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {t : Time}
  {v C c A η d : ℝ} {B : ℝ → ℝ}

lemma ordered (hp : MarkedClocks α P N M) (t : Time) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ᵐ[P] widthAt N M t a := by
  filter_upwards [search_event hp.1] with ω hw
  have hl := selected hw.1 hw.2 (marks (M ω)) t ha false
  have hr := selected hw.1 hw.2 (marks (M ω)) t ha true
  exact sub_nonneg.mpr (Int.cast_le.mpr (hr.bound _ _ hl.actual hl.close))

/-- The two signed means each receive half the mean width. -/
lemma signed_mean (p : Budget C c A η) (hp : MarkedClocks α P N M)
    (ht : Exceptions P N M v B t C c) (hb : 1 ≤ B t)
    (hh : η < P.real (high N M t v (p.J/B t) (4*p.D*B t)))
    (hi : ∀ τ, Integrable (start N M t (p.loss*B t) τ) P)
    (hd : d ≤ p.D/p.J * (η/4)) (τ : Bool) :
    d * B t^2 ≤ (if τ then 1 else -1) *
      ∫ ω, start N M t (p.loss*B t) τ ω ∂P := by
  have ha := (mul_pos p.lp (zero_lt_one.trans_le hb)).le
  have ho := opposite hp t ha
  have hp' := probability p hp ht hb hh
  have hq := mul_meas_ge_le_integral_of_nonneg (ordered hp t ha)
    (show Integrable (widthAt N M t (p.loss*B t)) P from (hi true).sub (hi false))
      (p.D/p.J * B t^2)
  have hg := (mul_le_mul_of_nonneg_left hp'
    (mul_nonneg (div_pos p.dp p.jp).le (sq_nonneg _))).trans hq
  unfold widthAt at hg
  rw [integral_sub (hi true) (hi false)] at hg
  have hr := mul_le_mul_of_nonneg_right hd (sq_nonneg (B t))
  cases τ <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;> linarith

end TetrominoDeposition.Cell.Direction
