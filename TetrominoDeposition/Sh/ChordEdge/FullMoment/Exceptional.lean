/-
Le Chen. P:sh-chord B5. The full 80th power on the exceptional reach event. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Depth
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

open Boxes (sites)

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
lemma high_sum (hμ : 0 < chordClock μ) {ω : Ω} (hn : good (N ω)) (hd : exactDepth (N ω))
    (hr : 0 ≤ r) (v : ℝ) :
    X μ N B v r ω ^ 80 ≤ ((8*rate μ + |v|)*r)^80 +
      factor v * ∑ z ∈ sites r, charge μ N r z ω := by
  have : Nonempty (sites r) := ⟨⟨0,Boxes.zero_site r⟩⟩
  obtain ⟨z,hz⟩ := exists_eq_ciSup_of_finite
    (f := fun i : sites r => max (chordScore μ N B r 0 i ω - r*v) 0)
  unfold X
  rw [← hz]
  exact (high_site hμ hn hd hr v z).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => charge μ N r i ω)
        (fun _ _ => (Real.exp_pos _).le) z.property) (factor_pos v)))

lemma vanishing (A F : ℝ) (hq : 0 < q) :
    ∀ᶠ r : ℝ in atTop,
      12*r * Real.exp (-(r/16)) * (A*r)^80 + F * (3*r*Real.exp (-r)) ≤ q := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (81:ℕ) (1/16)
    (by norm_num)).const_mul (12*A^80)).add
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (3*F))
  rw [mul_zero,mul_zero,add_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hq)] with r h
  simp only [Real.rpow_natCast] at h
  rw [show -(r/16) = -(1/16:ℝ)*r by ring]
  refine le_trans (le_of_eq ?_) h
  ring

/-- The reach event may be specified by an outer probability. Pass to
a measurable superset of equal mass before taking the integral. -/
theorem exceptional (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hs : Sizes μ P N B v)
    (hq : 0 < q) :
    ∀ᶠ r : ℝ in atTop, ∃ E : Set Ω, MeasurableSet E ∧ remote μ N B r ⊆ E ∧
      (∫ ω, E.indicator (fun z => X μ N B v r z ^ 80) ω ∂P) ≤ q := by
  let A := 8*rate μ + |v|
  filter_upwards [eventually_ge_atTop 1,vanishing A (factor v) hq] with r hr hq'
  let E := toMeasurable P (remote μ N B r)
  have he : MeasurableSet E := measurableSet_toMeasurable _ _
  refine ⟨E,he,subset_toMeasurable _ _,?_⟩
  have hr0 := zero_le_one.trans hr
  have hp : P.real E ≤ 12*r * Real.exp (-(r/16)) := by
    unfold E
    rw [Measure.real,measure_toMeasurable]
    exact remote_bound hμ hc hr
  have hi := ((power_eq ((hs r hr).2 r ⟨hr,le_rfl⟩).1).1).indicator he
  have hj : ∀ z ∈ sites r, Integrable (charge μ N r z) P :=
    fun z _ => (charge_int hμ hc hr0 z).1
  have hm := (integrable_const ((A*r)^80) (μ := P)).indicator he
  have hu := (integrable_finsetSum (sites r) hj).const_mul (factor v)
  refine le_trans (integral_mono_ae hi (hm.add hu) ?_) ?_
  · filter_upwards [search_event hc.1] with ω hw
    simp only [Pi.add_apply]
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h,indicator_of_mem h]
      exact high_sum hμ hw.1 hw.2 hr0 v
    · rw [indicator_of_notMem h,indicator_of_notMem h,zero_add]
      exact mul_nonneg (factor_pos v) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  simp only [Pi.add_apply]
  rw [integral_add hm hu,integral_indicator_const _ he,smul_eq_mul,integral_const_mul,
    integral_finsetSum _ hj]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hp (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (factor_pos v))) hq'
  have hh := Finset.sum_le_sum
    (fun z (_ : z ∈ sites r) => (charge_int hμ hc hr0 z).2)
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (site_count hr) (Real.exp_pos _).le)

end TetrominoDeposition.Sh.ChordEdge.FullMoment
