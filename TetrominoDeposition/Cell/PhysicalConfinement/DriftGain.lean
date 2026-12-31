/-
Le Chen. A sign test for the loss from an independent translate. Book, Chapter 16
(E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.DriftStats

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Y' D Z : Ω → ℝ} {c L K : ℝ}

/-- On the negative part of the first copy take the second copy.
This gives the same gap as conditioning Jensen on the first variable. -/
lemma copy_gain (hc : 0 < c) (hK : 0 ≤ K) (hm : Measurable Y)
    (hi : IndepFun Y Y' P) (he : IdentDistrib Y Y' P P)
    (hZ : FlatStats P Z c L)
    (hD : Integrable D P) (hD' : (∫ ω, D ω ∂P) ≤ c/4)
    (hb : ∀ᵐ ω ∂P, 0 ≤ D ω ∧ -K ≤ Y ω ∧ Y ω ≤ Z ω + D ω ∧ Y' ω ≤ Z ω + D ω) :
    Integrable Y P ∧ (∫ ω, Y ω ∂P) ≤ -(c/4) := by
  obtain ⟨hz,hu,hl,_⟩ := hZ
  have hy : Integrable Y P := by
    apply ((integrable_const K).add (hz.add hD).abs).mono' hm.aestronglyMeasurable
    filter_upwards [hb] with ω h
    change ‖Y ω‖ ≤ K + |Z ω + D ω|
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · linarith only [h.2.1,abs_nonneg (Z ω + D ω)]
    · linarith only [h.2.2.1,le_abs_self (Z ω + D ω),hK]
  let f := (Iic (0:ℝ)).indicator fun _ => (1:ℝ)
  let I := f ∘ Y
  have hf : Measurable f := measurable_const.indicator measurableSet_Iic
  have hI (ω : Ω) : 0 ≤ I ω ∧ I ω ≤ 1 := by
    simp only [I,Function.comp_apply,f,indicator]
    split <;> simp
  have hj : Integrable I P := by
    apply (integrable_const (1:ℝ)).mono' (hf.comp hm).aestronglyMeasurable
    exact Eventually.of_forall fun ω => (Real.norm_of_nonneg (hI ω).1).trans_le (hI ω).2
  have hx : IndepFun I Y' P := hi.comp hf measurable_id
  have hk := he.integrable_iff.mp hy
  have hp : Integrable (fun ω => max (-Z ω) 0) P := hz.neg.sup (integrable_const _)
  have h := integral_mono_ae ((hy.add (hx.integrable_mul hj hk)).add hp)
    ((hz.add hD).add hD) (by
      filter_upwards [hb] with ω hw
      change Y ω + I ω * Y' ω + max (-Z ω) 0 ≤ Z ω + D ω + D ω
      simp only [I,Function.comp_apply,f,indicator,mem_Iic]
      split
      · rw [one_mul,add_max]
        exact max_le (by linarith only [hw.2.2.1,hw.2.2.2])
          (by linarith only [hw.1,hw.2.2.2,‹Y ω ≤ 0›])
      · rw [zero_mul,add_zero,add_max]
        exact max_le (by linarith only [hw.2.2.1,‹¬ Y ω ≤ 0›])
          (by linarith only [hw.1,hw.2.2.1]))
  rw [integral_add' (hy.add (hx.integrable_mul hj hk)) hp,integral_add' hy
    (hx.integrable_mul hj hk),hx.integral_mul_eq_mul_integral hj.aestronglyMeasurable
    hk.aestronglyMeasurable,← he.integral_eq,integral_add' (hz.add hD) hD,
    integral_add' hz hD] at h
  have h₀ := integral_nonneg (μ := P) (f := I) fun ω => (hI ω).1
  have h₁ := integral_mono hj (integrable_const (1:ℝ)) fun ω => (hI ω).2
  rw [integral_const,probReal_univ,one_smul] at h₁
  refine ⟨hy,?_⟩
  by_contra! hbad
  linarith only [h,hu,hl,hD',hbad,mul_le_mul_of_nonneg_right h₁ hc.le,
    mul_le_mul_of_nonneg_left hbad.le h₀]

end TetrominoDeposition.Cell.PhysicalConfinement
