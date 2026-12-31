/-
Le Chen. Contraction of the range across an independent last block. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Target
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace TetrominoDeposition.Ring.Passages

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {q : ℝ} {X Y Z : Ω → ℝ} {E : Set Ω}

lemma indicator_lpNorm (hq : 0 < q) (hx : MemLp X (ENNReal.ofReal q) P)
    (hE : MeasurableSet E) (hi : IndepFun X (E.indicator (fun _ => (1 : ℝ))) P) :
    lpNorm (E.indicator X) (ENNReal.ofReal q) P =
      (P.real E) ^ (1/q) * lpNorm X (ENNReal.ofReal q) P := by
  let I := E.indicator (fun _ => (1 : ℝ))
  have mi : Measurable I := measurable_const.indicator hE
  have mq : Measurable (fun x : ℝ => ‖x‖ ^ q) :=
    (measurable_id : Measurable (id : ℝ → ℝ)).norm.pow_const q
  have hi' : IndepFun (fun ω => ‖X ω‖ ^ q) I P := hi.comp mq measurable_id
  have hmul : (∫ ω, ‖X ω‖ ^ q * I ω ∂P) = (∫ ω, ‖X ω‖ ^ q ∂P) * ∫ ω, I ω ∂P :=
    hi'.integral_fun_mul_eq_mul_integral
      (hx.aestronglyMeasurable.norm.aemeasurable.pow_const q).aestronglyMeasurable
      mi.aestronglyMeasurable
  have hI : (∫ ω, I ω ∂P) = P.real E := by
    unfold I
    rw [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one]
  have hs (ω : Ω) : ‖E.indicator X ω‖ ^ q = ‖X ω‖ ^ q * I ω := by
    unfold I
    by_cases hw : ω ∈ E
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, mul_one]
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw,
        norm_zero, Real.zero_rpow hq.ne', mul_zero]
  have he := (ENNReal.ofReal_pos.mpr hq).ne'
  have mt := (hx.indicator hE.nullMeasurableSet).aestronglyMeasurable
  have hnonneg : 0 ≤ ∫ ω, ‖X ω‖ ^ q ∂P :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [lpNorm_eq_integral_norm_rpow_toReal he ENNReal.ofReal_ne_top mt,
    lpNorm_eq_integral_norm_rpow_toReal he ENNReal.ofReal_ne_top hx.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le]
  simp_rw [hs]
  rw [hmul, hI, Real.mul_rpow hnonneg measureReal_nonneg, one_div, mul_comm]

lemma contract [IsProbabilityMeasure P] (hq : 1 ≤ q)
    (hx : MemLp X (ENNReal.ofReal q) P) (hy : Measurable Y) (hn : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hz : MemLp Z (ENNReal.ofReal q) P) (hE : MeasurableSet E) (hp : P.real E ≤ 1/4)
    (hi : IndepFun X (E.indicator (fun _ => (1 : ℝ))) P) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ᵐ ω ∂P, Y ω ≤ (if ω ∈ E then X ω else b) + Z ω) :
    MemLp Y (ENNReal.ofReal q) P ∧
      lpNorm Y (ENNReal.ofReal q) P ≤
        (1/4 : ℝ) ^ (1/q) * lpNorm X (ENNReal.ofReal q) P + b + lpNorm Z (ENNReal.ofReal q) P := by
  let e := ENNReal.ofReal q
  let c := fun _ : Ω => b
  have hq' := zero_lt_one.trans_le hq
  have he : 1 ≤ e := ENNReal.one_le_ofReal.mpr hq
  have hc : MemLp c e P := memLp_const b
  have hm : MemLp (E.indicator X) e P := hx.indicator hE.nullMeasurableSet
  have hg := (hm.add hc).add hz
  have hdom : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ (E.indicator X + c + Z) ω := by
    filter_upwards [hn, h] with ω hω hh
    rw [Real.norm_eq_abs, abs_of_nonneg hω]
    refine hh.trans ?_
    change (if ω ∈ E then X ω else b) + Z ω ≤ E.indicator X ω + b + Z ω
    refine add_le_add ?_ le_rfl
    by_cases hw : ω ∈ E
    · rw [ite_eq_left hw, Set.indicator_of_mem hw]
      exact le_add_of_nonneg_right hb
    · rw [ite_eq_right hw, Set.indicator_of_notMem hw, zero_add]
  have hc' : lpNorm c e P = b := by
    unfold c
    rw [lpNorm_const' (zero_lt_one.trans_le he).ne' ENNReal.ofReal_ne_top]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, Real.one_rpow,
      mul_one, Real.norm_eq_abs, abs_of_nonneg hb]
  have hi' : lpNorm (E.indicator X) e P ≤ (1/4 : ℝ) ^ (1/q) * lpNorm X e P := by
    rw [indicator_lpNorm hq' hx hE hi]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow measureReal_nonneg hp (one_div_nonneg.mpr hq'.le)) lpNorm_nonneg
  refine ⟨hg.mono' hy.aestronglyMeasurable hdom, ?_⟩
  calc
    _ ≤ lpNorm (E.indicator X + c + Z) e P :=
      ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real hy.aestronglyMeasurable hdom)
    _ ≤ lpNorm (E.indicator X + c) e P + lpNorm Z e P := lpNorm_add_le (hm.add hc) he
    _ ≤ _ := add_le_add ((lpNorm_add_le (g := c) hm he).trans (add_le_add hi' hc'.le)) le_rfl

end TetrominoDeposition.Ring.Passages
