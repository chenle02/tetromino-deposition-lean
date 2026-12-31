/- Le Chen. B2–B4. Moment bounds on the exceptional sets of Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.PartsTarget
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n A B a b e : ℝ} {X Y : Ω → ℝ} {E : Set Ω}

lemma dominated (hy : Bound P Y p B) (hx : AEStronglyMeasurable X P)
    (h : ∀ᵐ ω ∂P, ‖X ω‖ ≤ Y ω) : Bound P X p B :=
  ⟨hy.1.mono' hx h,
    (ENNReal.toReal_mono hy.1.eLpNorm_ne_top (eLpNorm_mono_ae_real hx h)).trans hy.2⟩

lemma scale_bound (hx : Bound P X p A) (ha : 0 ≤ a) (h : a*A ≤ B) :
    Bound P (fun ω => a * X ω) p B := by
  refine ⟨hx.1.const_mul a, ?_⟩
  change lpNorm (a • X) _ _ ≤ _
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left hx.2 ha).trans h

lemma sum_bound {I : Finset ℕ} (hI : I.Nonempty) {F : ℕ → Ω → ℝ}
    (hp : 1 ≤ p) (h : ∀ j ∈ I, Bound P (F j) p A) :
    Bound P (fun ω => (2 / I.card : ℝ) * (∑ j ∈ I, F j) ω) p (2*A) := by
  have hF := fun j hj => (h j hj).1
  have hc : 0 < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hI
  refine scale_bound (A := (I.card : ℝ) * A) ⟨memLp_finsetSum' I hF, ?_⟩
    (by positivity) (by rw [← mul_assoc, div_mul_cancel₀ _ hc.ne'])
  refine (lpNorm_sum_le hF (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  simpa using Finset.sum_le_sum (s := I) (fun j hj => (h j hj).2)

lemma combine {F : Set Ω} (hE : P.real Eᶜ ≤ A * n ^ b) (hF : P.real Fᶜ ≤ B * n ^ b) :
    P.real (E ∩ F)ᶜ ≤ (A+B) * n ^ b := by
  rw [compl_inter, add_mul]
  exact (measureReal_union_le _ _).trans (add_le_add hE hF)

lemma avoid (hE : P.real E ≤ A * n ^ b) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ A * n ^ b ∧ ∀ ω ∈ G, ω ∉ E := by
  refine ⟨(toMeasurable P E)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_,
    fun _ h hx => h (subset_toMeasurable _ _ hx)⟩
  rwa [compl_compl, Measure.real, measure_toMeasurable]

variable [IsProbabilityMeasure P]

/-- Restrict the measure before trading the 2p moment for the p moment. -/
lemma rare (hp : 1 ≤ p) (hn : 1 ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : Bound P X (2*p) (A * n ^ a)) (hE : MeasurableSet E)
    (h : P.real E ≤ B * n ^ (-b)) (he : a - b / (2*p) ≤ e) :
    Bound P (E.indicator X) p ((A * B ^ (2*p)⁻¹) * n ^ e) := by
  have hp' : 0 < p := by linarith
  have hn' : 0 < n := by linarith
  have hpq := ENNReal.ofReal_le_ofReal (show p ≤ 2*p by linarith)
  refine ⟨(hx.1.mono_exponent hpq).indicator hE.nullMeasurableSet, ?_⟩
  have hi := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq
    (hx.1.aestronglyMeasurable.restrict (s := E))
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp'.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*p),
    show 1/p - 1/(2*p) = (2*p)⁻¹ by field_simp; ring] at hi
  rw [← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hE.nullMeasurableSet]
  have hi' := hi.trans (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure X Measure.restrict_le_self) (by positivity))
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hx.1.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top P E))) hi'
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eLpNorm] at ht
  refine ht.trans ((mul_le_mul hx.2 (Real.rpow_le_rpow measureReal_nonneg h
    (by positivity : 0 ≤ (2*p)⁻¹)) (by positivity) (by positivity)).trans ?_)
  rw [Real.mul_rpow hB (by positivity), ← Real.rpow_mul hn'.le,
    mul_mul_mul_comm, ← Real.rpow_add hn', neg_mul, ← div_eq_mul_inv, ← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn he) (by positivity)

omit [IsProbabilityMeasure P] in
lemma split_bound (hp : 1 ≤ p) (hx : Bound P X (2*p) a)
    (hy : Bound P Y p (A * n ^ e)) (he : Bound P (Eᶜ.indicator X) p (B * n ^ e))
    (h : ∀ ω, 0 ≤ X ω ∧ 0 ≤ Y ω ∧ (ω ∈ E → X ω ≤ Y ω)) :
    Bound P X p ((A+B) * n ^ e) := by
  rw [add_mul]
  refine dominated (Y := Y + Eᶜ.indicator X)
    ⟨hy.1.add he.1, (lpNorm_add_le hy.1 (ENNReal.one_le_ofReal.mpr hp)).trans
      (add_le_add hy.2 he.2)⟩ hx.1.aestronglyMeasurable (.of_forall fun ω => ?_)
  obtain ⟨hX,hY,hXY⟩ := h ω
  rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hX]
  by_cases hω : ω ∈ E
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hω), add_zero]
    exact hXY hω
  · rw [indicator_of_mem (mem_compl hω)]
    exact le_add_of_nonneg_left hY

omit [IsProbabilityMeasure P] in
lemma polynomial {S : Scales} {C₀ c₀ : ℝ} {d : Data} (hd : d.Allowed S C₀ c₀)
    {k : ℕ} (hk : k ≤ 4) (hA : 0 ≤ A) (hx : Bound P X p (A * (d.T : ℝ)^k)) :
    Bound P X p (A * d.n ^ (4 * C₀)) := by
  have hT := hd.1.trans hd.2.1
  have hn := zero_le_one.trans hd.1
  refine ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_left ?_ hA)⟩
  calc (d.T : ℝ)^k ≤ (d.T : ℝ)^4 := pow_le_pow_right₀ hT hk
       _ ≤ (d.n ^ C₀)^4 := by gcongr; exact hd.2.2.1
       _ = _ := by rw [mul_comm, ← Real.rpow_mul_natCast hn]; norm_num

end TetrominoDeposition.Sh.Cuts.Parts
