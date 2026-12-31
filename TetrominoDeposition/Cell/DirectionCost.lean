module

public import TetrominoDeposition.Cell.DirectionProbability

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {t : Time}
  {v a C c u : ℝ} {B : ℝ → ℝ}

/-- Joint cost in the units of E:tt-directions. -/
def expense (N : Ω → Counts) (M : Ω → Bits) (t : Time) (v b a : ℝ) (τ : Bool) (ω : Ω) :=
  |start N M t (a*b) τ ω| / b^2 +
    max 0 ((t:ℝ)*v - reward N M t (a*b) τ ω) / b

omit [IsProbabilityMeasure P] in
lemma start_meas (hp : MarkedClocks α P N M) (t : Time) (a : ℝ) (τ : Bool) :
    Measurable (start N M t a τ) :=
  (measurable_of_countable (fun x : ℤ => (x:ℝ))).comp (chosen_meas hp t a τ).fst

omit [IsProbabilityMeasure P] in
lemma expense_meas (hp : MarkedClocks α P N M) (t : Time) (v b a : ℝ) (τ : Bool) :
    Measurable (expense N M t v b a τ) := by
  have h₁ := start_meas hp t (a*b) τ
  have h₂ : Measurable (reward N M t (a*b) τ) :=
    (measurable_of_countable (fun x : ℤ => (x:ℝ))).comp (chosen_meas hp t (a*b) τ).snd
  unfold expense
  fun_prop

omit [MeasurableSpace Ω] in
lemma expense_lower (N : Ω → Counts) (M : Ω → Bits) (t : Time) (v a : ℝ) (τ : Bool)
    {b : ℝ} (hb : 0 < b) (ω : Ω) :
    |start N M t (a*b) τ ω| / b^2 ≤ expense N M t v b a τ ω :=
  le_add_of_nonneg_right (div_nonneg (le_max_left _ _) hb.le)

lemma expense_tail (hp : MarkedClocks α P N M) (hx : Exceptions P N M v B t C c)
    (hb : 0 < B t) (ha : 0 < a) (τ : Bool) (hu : 1 ≤ u) :
    P.real {ω | u < expense N M t v (B t) a τ ω / (5+3*a)} ≤
      2*C * Real.exp (-(c*u)) := by
  refine le_trans (real_mono_ae ?_) (hx u hu 0)
  filter_upwards [search_event hp.1] with ω hw
  intro h
  by_contra hg
  have hq : Extreme (N ω) (marks (M ω)) t (a*B t) τ (chosen N M t (a*B t) τ ω) :=
    selected hw.1 hw.2 _ _ (mul_pos ha hb).le _
  obtain ⟨hr,hs⟩ := displace hg hb hq.actual hq.close
  rw [Int.cast_zero,sub_zero] at hs
  have h₁ : |start N M t (a*B t) τ ω| / B t^2 ≤ 4*u + 2*a :=
    (div_le_iff₀ (sq_pos_of_pos hb)).mpr hs
  have h₂ : max 0 ((t:ℝ)*v - reward N M t (a*B t) τ ω) / B t ≤ u+a :=
    (div_le_iff₀ hb).mpr (max_le (mul_nonneg (add_nonneg (zero_le_one.trans hu) ha.le) hb.le) hr)
  apply (show u < expense N M t v (B t) a τ ω / (5+3*a) from h).not_ge
  apply (div_le_iff₀ (by positivity : 0 < 5+3*a)).mpr
  unfold expense
  nlinarith

end TetrominoDeposition.Cell.Direction
