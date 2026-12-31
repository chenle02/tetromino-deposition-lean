/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Pair/EndTime.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Lift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {t s : Time} {n d : ℕ} {a i : ℤ} {h : ℝ}

/-- Restrict only the cut. The clock record and both scores keep the
full duration t. -/
def early (μ : Measure Ω) (N : Ω → Counts) (t : Time) (n p : ℕ) (h X : ℝ) : ℝ≥0∞ :=
  ∑' a, weight p a * ∫⁻ r in Ioc (0:ℝ) (t:ℝ),
    (Ioc (0:ℝ) X).indicator (fun v => Gains.M t v.toNNReal n a h μ N) r

omit [IsProbabilityMeasure μ] in
lemma all_early (μ : Measure Ω) (N : Ω → Counts) (t : Time) (n p : ℕ) (h : ℝ)
    {X : ℝ} (ht : (t:ℝ) ≤ X) : positions μ N t n p h = early μ N t n p h X := by
  refine tsum_congr fun a => congrArg (fun z => weight p a * z) ?_
  refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  rw [indicator_of_mem (show r ∈ Ioc (0:ℝ) X from ⟨hr.1,hr.2.trans ht⟩)]
  rfl

lemma early_le (hc : Clocks μ N) (t : Time) (n p : ℕ) (h X : ℝ) (B : ℝ≥0∞)
    (hb : ∀ s : Time, s ≤ t → (∑' a, weight p a * Gains.M t s n a h μ N) ≤ B) :
    early μ N t n p h X ≤ B * ENNReal.ofReal X := by
  let ν := volume.restrict (Ioc (0:ℝ) (t:ℝ))
  let V := fun a r => (Ioc (0:ℝ) X).indicator (fun v => Gains.M t v.toNNReal n a h μ N) r
  have mv (a) : AEMeasurable (V a) ν :=
    (Gains.mean_near_ae hc t n a h).indicator measurableSet_Ioc
  have mw (a) : AEMeasurable (fun r => weight p a * V a r) ν :=
    (mv a).const_mul _
  change (∑' a, weight p a * ∫⁻ r, V a r ∂ν) ≤ _
  calc
    _ = ∫⁻ r, ∑' a, weight p a * V a r ∂ν := by
      rw [lintegral_tsum mw]
      exact tsum_congr fun a => (lintegral_const_mul'' _ (mv a)).symm
    _ ≤ ∫⁻ r, (Ioc (0:ℝ) X).indicator (fun _ => B) r ∂ν := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := (t:ℝ)))]
        with r hr
      by_cases hx : r ∈ Ioc (0:ℝ) X
      · simp only [V,indicator_of_mem hx]
        exact hb _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)
      · simp [V,hx]
    _ ≤ _ := by
      rw [lintegral_indicator measurableSet_Ioc,setLIntegral_const]
      exact mul_le_mul_right ((Measure.restrict_le_self (μ := volume) (s := Ioc (0:ℝ) (t:ℝ))
        (Ioc (0:ℝ) X)).trans_eq (by rw [Real.volume_Ioc,sub_zero])) _

/-- Absorb the length h^P of the end interval in a larger constant. -/
lemma early_cost {C γ : ℝ} (P : ℝ) (hp : 0 ≤ P) (hc : 0 < C) (hg : 0 < γ) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ h T : ℝ, 1 ≤ h → 0 ≤ T →
      ENNReal.ofReal (C*T * Real.exp (C*h^γ)) * ENNReal.ofReal (h^P) ≤
        ENNReal.ofReal (E*T * Real.exp (E*h^γ)) := by
  let E := max 1 (C+P/γ)
  have he : C + P/γ ≤ E := le_max_right _ _
  have hce : C ≤ E := (le_add_of_nonneg_right (by positivity)).trans he
  refine ⟨E,le_max_left _ _,fun h T hh hT => ?_⟩
  have h0 := zero_lt_one.trans_le hh
  rw [← ENNReal.ofReal_mul (by positivity),mul_assoc,Real.rpow_def_of_pos h0 P,
    ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul (mul_le_mul_of_nonneg_right hce hT) _ (by positivity)
    (mul_nonneg (hc.le.trans hce) hT)
  apply Real.exp_le_exp.mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
  rw [add_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Real.log_le_rpow_div h0.le hg)
    hp).trans_eq (by ring))

end TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound
