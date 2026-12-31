/-
Le Chen. From threshold association to the level-set inequality used for nearby slopes (A1b).
Book, Chapter 14: "by truncation and approximation of the indicator from below". Here: the
layer-cake formula on the positive and negative parts of Y, with strict thresholds only.
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Speed

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ} {c : ℝ}

/-- The positive part: a threshold inequality at every level of Y bounds the
mean of Y⁺ on A below by P(A) times its mean. -/
lemma pos_part_assoc {A : Set Ω} (hA : MeasurableSet A) (hY : Measurable Y)
    (h : ∀ t : ℝ, P.real A * P.real {ω | t < Y ω} ≤ P.real (A ∩ {ω | t < Y ω})) :
    P A * ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (Y ω) ∂(P.restrict A) := by
  have hp : ∀ (μ : Measure Ω), ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (max (Y ω) 0) ∂μ := fun μ => by
    congr 1; ext ω
    rcases le_total (Y ω) 0 with h0 | h0
    · simp [max_eq_right h0, ENNReal.ofReal_of_nonpos h0]
    · simp [max_eq_left h0]
  have hm : Measurable fun ω => max (Y ω) 0 := hY.max measurable_const
  have hnn : ∀ (μ : Measure Ω), 0 ≤ᵐ[μ] fun ω => max (Y ω) 0 :=
    fun μ => Filter.Eventually.of_forall fun ω => le_max_right _ _
  have hlm : Measurable fun t : ℝ => P {a | t < max (Y a) 0} := by
    refine Antitone.measurable fun s t hst => measure_mono ?_
    intro a (ha : t < max (Y a) 0)
    exact (lt_of_le_of_lt hst ha : s < max (Y a) 0)
  rw [hp, hp, lintegral_eq_lintegral_meas_lt _ (hnn _) hm.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (hnn _) hm.aemeasurable, ← lintegral_const_mul _ hlm]
  refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have e : {a | t < max (Y a) 0} = {a | t < Y a} := by
    ext a; simp only [mem_setOf_eq, lt_max_iff]; constructor
    · rintro (h1 | h1)
      · exact h1
      · exact absurd h1 (not_lt.mpr ht.le)
    · exact Or.inl
  have hT : MeasurableSet {a | t < Y a} := measurableSet_lt measurable_const hY
  rw [e, Measure.restrict_apply hT, inter_comm,
    ← ofReal_measureReal (measure_ne_top P A), ← ofReal_measureReal (measure_ne_top P _),
    ← ofReal_measureReal (measure_ne_top P _), ← ENNReal.ofReal_mul measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (h t)

/-- The negative part: the same inequality for the strict events {−t < Y}
bounds the mean of Y⁻ on A above by P(A) times its mean. -/
lemma neg_part_assoc {A : Set Ω} (hA : MeasurableSet A) (hY : Measurable Y)
    (h : ∀ t : ℝ, P.real A * P.real {ω | t < Y ω} ≤ P.real (A ∩ {ω | t < Y ω})) :
    ∫⁻ ω, ENNReal.ofReal (-Y ω) ∂(P.restrict A) ≤ P A * ∫⁻ ω, ENNReal.ofReal (-Y ω) ∂P := by
  have hp : ∀ (μ : Measure Ω), ∫⁻ ω, ENNReal.ofReal (-Y ω) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (max (-Y ω) 0) ∂μ := fun μ => by
    congr 1; ext ω
    rcases le_total (-Y ω) 0 with h0 | h0
    · simp [max_eq_right h0, ENNReal.ofReal_of_nonpos h0]
    · simp [max_eq_left h0]
  have hm : Measurable fun ω => max (-Y ω) 0 := hY.neg.max measurable_const
  have hnn : ∀ (μ : Measure Ω), 0 ≤ᵐ[μ] fun ω => max (-Y ω) 0 :=
    fun μ => Filter.Eventually.of_forall fun ω => le_max_right _ _
  have hlm : Measurable fun t : ℝ => P {a | t ≤ max (-Y a) 0} := by
    refine Antitone.measurable fun s t hst => measure_mono ?_
    intro a (ha : t ≤ max (-Y a) 0)
    exact (le_trans hst ha : s ≤ max (-Y a) 0)
  rw [hp, hp, lintegral_eq_lintegral_meas_le _ (hnn _) hm.aemeasurable,
    lintegral_eq_lintegral_meas_le _ (hnn _) hm.aemeasurable, ← lintegral_const_mul _ hlm]
  refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have e : {a | t ≤ max (-Y a) 0} = {a | Y a ≤ -t} := by
    ext a; simp only [mem_setOf_eq, le_max_iff]; constructor
    · rintro (h1 | h1)
      · linarith
      · exact absurd h1 (not_le.mpr ht)
    · intro h1; left; linarith
  have hT : MeasurableSet {a | Y a ≤ -t} := measurableSet_le hY measurable_const
  have hS : MeasurableSet {a | -t < Y a} := measurableSet_lt measurable_const hY
  have hc : {a | Y a ≤ -t} = {a | -t < Y a}ᶜ := by ext a; simp
  -- P(A ∩ {Y ≤ −t}) = P(A) − P(A ∩ {−t < Y}) ≤ P(A)(1 − P(−t < Y)).
  have h1 : P.real (A ∩ {a | Y a ≤ -t}) + P.real (A ∩ {a | -t < Y a}) = P.real A := by
    rw [hc, add_comm, ← diff_eq]
    exact measureReal_inter_add_diff (s := A) hS
  have h2 : P.real {a | Y a ≤ -t} = 1 - P.real {a | -t < Y a} := by
    rw [hc]; exact probReal_compl_eq_one_sub hS
  have key : P.real (A ∩ {a | Y a ≤ -t}) ≤ P.real A * P.real {a | Y a ≤ -t} := by
    have := h (-t); rw [h2]; nlinarith
  rw [e, Measure.restrict_apply hT, inter_comm,
    ← ofReal_measureReal (measure_ne_top P A), ← ofReal_measureReal (measure_ne_top P _),
    ← ofReal_measureReal (measure_ne_top P _), ← ENNReal.ofReal_mul measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal key

/-- Threshold association at one level c of X gives the level-set inequality
P(c < X) E Y ≤ E[1{c < X} Y]. -/
lemma level_assoc (hX : Measurable X) (hY : Measurable Y) (hi : Integrable Y P)
    (h : ∀ t : ℝ, P.real {ω | c < X ω} * P.real {ω | t < Y ω} ≤
      P.real {ω | c < X ω ∧ t < Y ω}) :
    P.real {ω | c < X ω} * (∫ ω, Y ω ∂P) ≤ ∫ ω in {ω | c < X ω}, Y ω ∂P := by
  set A := {ω | c < X ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hX
  have h' : ∀ t : ℝ, P.real A * P.real {ω | t < Y ω} ≤ P.real (A ∩ {ω | t < Y ω}) :=
    fun t => h t
  have k1 := pos_part_assoc hA hY h'
  have k2 := neg_part_assoc hA hY h'
  have f1 := hi.lintegral_lt_top
  have f2 := hi.neg.lintegral_lt_top
  have f3 := (hi.restrict (s := A)).lintegral_lt_top
  have f4 := (hi.restrict (s := A)).neg.lintegral_lt_top
  simp only [Pi.neg_apply] at f2 f4
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi.restrict]
  have t1 := ENNReal.toReal_mono f3.ne k1
  have t2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top P A) f2.ne) k2
  rw [ENNReal.toReal_mul] at t1 t2
  change P.real A * _ ≤ _ at t1
  change _ ≤ P.real A * _ at t2
  nlinarith

end TetrominoDeposition.Speed
