/-
Le Chen. The cost of intersecting with the two connections in a layer cake. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Free.Objects
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)

variable {μ : Measure AxisZ} {U W : AxisZ → ℝ}

lemma integrate_tails (hm : Measurable W) (hw : ∀ X, 0 ≤ W X)
    (hi : Integrable U μ) (hu : ∀ X, 0 ≤ U X)
    (ht : ∀ r : ℝ, 0 < r → μ {X | r < W X} ≤ 2 * μ {X | r < U X}) :
    Integrable W μ ∧ (∫ X, W X ∂μ) ≤ 2 * ∫ X, U X ∂μ := by
  have hn : 0 ≤ᵐ[μ] W := Eventually.of_forall hw
  have hp : 0 ≤ᵐ[μ] U := Eventually.of_forall hu
  have hh : (∫⁻ X, ENNReal.ofReal (W X) ∂μ) ≤ ENNReal.ofReal (2 * ∫ X, U X ∂μ) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ofReal_integral_eq_lintegral_ofReal hi hp,
      lintegral_eq_lintegral_meas_lt μ hn hm.aemeasurable,
      lintegral_eq_lintegral_meas_lt μ hp hi.aemeasurable,
      ← lintegral_const_mul' _ _ (by norm_num)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ht r hr
  have hW : Integrable W μ :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).2 (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hW hn] at hh
  exact ⟨hW,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (integral_nonneg hu))).1 hh⟩

lemma twice_of_half {a b c : ℝ≥0∞} (hb : 1/2 ≤ b.toReal) (hab : a*b ≤ c) :
    a ≤ 2*c := by
  have hk : ENNReal.ofReal (1/2) ≤ b :=
    (ENNReal.ofReal_le_ofReal hb).trans ENNReal.ofReal_toReal_le
  have he : 2 * ENNReal.ofReal (1/2) = 1 := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc
    a = 2 * (a * ENNReal.ofReal (1/2)) := by rw [mul_left_comm, he, mul_one]
    _ ≤ 2*c := mul_le_mul_right (mul_le_mul_right hk a |>.trans hab) 2

lemma associated_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → AxisZ}
    {F : Set AxisZ} {V : AxisZ → ℝ≥0∞}
    (hf : MeasurePreserving f P μ)
    (hm : Measurable V) (hi : Integrable U μ) (hu : Measurable U) (hp : ∀ X, 0 < U X)
    (he : MeasurableSet F) (hb : 1/2 ≤ μ.real F)
    (ht : ∀ t : ℝ≥0∞, μ {X | t < V X} * μ F ≤ μ ({X | t < V X} ∩ F))
    (h : ∀ᵐ ω ∂P, f ω ∈ F → V (f ω) ≤ ENNReal.ofReal (U (f ω))) :
    Integrable (fun X => (V X).toReal) μ ∧
      (∫ X, (V X).toReal ∂μ) ≤ 2 * ∫ X, U X ∂μ := by
  refine integrate_tails hm.ennreal_toReal (fun _ => ENNReal.toReal_nonneg) hi
    (fun X => (hp X).le) ?_
  intro r hr
  let t := ENNReal.ofReal r
  have hh : {X | r < (V X).toReal} ⊆ {X | t < V X} :=
    fun X hX => ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hX)).2 hX).trans_le
      ENNReal.ofReal_toReal_le
  refine (measure_mono hh).trans (twice_of_half hb ((ht t).trans ?_))
  rw [← hf.measure_preimage ((measurableSet_lt measurable_const hm).inter he).nullMeasurableSet,
      ← hf.measure_preimage (measurableSet_lt measurable_const hu).nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [h] with ω hω hX
  exact (ENNReal.ofReal_lt_ofReal_iff (hp _)).1 (hX.1.trans_le (hω hX.2))

end TetrominoDeposition.Shells.Free
