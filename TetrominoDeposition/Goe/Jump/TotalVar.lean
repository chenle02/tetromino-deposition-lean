/-
Le Chen. Two laws that differ by at most ε on every measurable set.
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TetrominoDeposition.Goe.Jump

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The two laws differ by at most ε on every measurable set. -/
def TV (ε : ℝ) (μ ν : Measure X) : Prop :=
  ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ ε

lemma TV.refl (μ : Measure X) : TV 0 μ μ := fun A _ => by simp

lemma TV.symm {ε : ℝ} {μ ν : Measure X} (h : TV ε μ ν) : TV ε ν μ := fun A hA => by
  rw [abs_sub_comm]; exact h A hA

lemma TV.trans {ε ε' : ℝ} {μ ν ρ : Measure X} (h : TV ε μ ν) (h' : TV ε' ν ρ) :
    TV (ε + ε') μ ρ := fun A hA =>
  (abs_sub_le _ (ν.real A) _).trans (add_le_add (h A hA) (h' A hA))

lemma TV.mono {ε ε' : ℝ} {μ ν : Measure X} (h : TV ε μ ν) (hε : ε ≤ ε') : TV ε' μ ν :=
  fun A hA => (h A hA).trans hε

lemma TV.map {ε : ℝ} {μ ν : Measure X} (h : TV ε μ ν) {φ : X → Y} (hφ : Measurable φ) :
    TV ε (μ.map φ) (ν.map φ) := fun A hA => by
  rw [map_measureReal_apply hφ hA, map_measureReal_apply hφ hA]
  exact h _ (hφ hA)

/-- Independent extra data. -/
lemma TV.prod_left {ε : ℝ} {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : TV ε μ ν) (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    TV ε (ρ.prod μ) (ρ.prod ν) := fun A hA => by
  have e (μ : Measure X) [IsProbabilityMeasure μ] :
      (ρ.prod μ).real A = ∫ y, μ.real (Prod.mk y ⁻¹' A) ∂ρ ∧
        Integrable (fun y => μ.real (Prod.mk y ⁻¹' A)) ρ := by
    have m : Measurable fun y => μ (Prod.mk y ⁻¹' A) := measurable_measure_prodMk_left hA
    constructor
    · rw [measureReal_def, Measure.prod_apply hA]
      exact (integral_toReal m.aemeasurable (.of_forall fun z => measure_lt_top _ _)).symm
    · exact (integrable_const (1 : ℝ)).mono' m.ennreal_toReal.aestronglyMeasurable
        (.of_forall fun z => by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [(e μ).1, (e ν).1, ← integral_sub (e μ).2 (e ν).2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε) (.of_forall fun y => ?_)).trans (by simp)
  exact h _ (measurable_prodMk_left hA)

lemma TV.prod_right {ε : ℝ} {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : TV ε μ ν) (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    TV ε (μ.prod ρ) (ν.prod ρ) := by
  have := (h.prod_left ρ).map measurable_swap
  rwa [Measure.prod_swap, Measure.prod_swap] at this

/-- Two random elements that agree off a small event. -/
lemma TV.of_agree {ε : ℝ} (hε : 0 ≤ ε) {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → Y}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {N : Set X}
    (hN : μ N ≤ ENNReal.ofReal ε) (h : ∀ x ∉ N, f x = g x) : TV ε (μ.map f) (μ.map g) := by
  intro A hA
  have n : μ.real N ≤ ε := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hε hN
  have a (f g : X → Y) (h : ∀ x ∉ N, f x = g x) :
      μ.real (f ⁻¹' A) ≤ μ.real (g ⁻¹' A) + ε := by
    have : f ⁻¹' A ⊆ g ⁻¹' A ∪ N := fun x hx => by
      by_cases hn : x ∈ N
      · exact Or.inr hn
      · refine Or.inl ?_
        rw [mem_preimage, ← h x hn]
        exact hx
    exact (measureReal_mono this).trans ((measureReal_union_le _ _).trans (by linarith))
  rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hf hA,
    Measure.map_apply_of_aemeasurable hg hA, abs_le]
  have h1 := a g f fun x hx => (h x hx).symm
  have h2 := a f g h
  rw [measureReal_def, measureReal_def] at h1 h2
  constructor <;> linarith

/-- Integrals of bounded functions. -/
theorem TV.integral {ε : ℝ} {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : TV ε μ ν) {F : X → ℝ} (mF : Measurable F) {C : ℝ} (hC : 0 < C) (bF : ∀ x, |F x| ≤ C) :
    |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤ 2 * C * ε := by
  let G : X → ℝ := fun x => (F x + C) / (2 * C)
  have mG : Measurable G := (mF.add_const C).div_const _
  have G0 (x) : 0 ≤ G x := div_nonneg (by linarith [(abs_le.1 (bF x)).1]) (by linarith)
  have G1 (x) : G x ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith [(abs_le.1 (bF x)).2]
  have iG (μ : Measure X) [IsProbabilityMeasure μ] : Integrable G μ :=
    (integrable_const (1 : ℝ)).mono' mG.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_of_nonneg (G0 x)]; exact G1 x)
  have lay (μ : Measure X) [IsProbabilityMeasure μ] :
      ∫ x, G x ∂μ = ∫ s in Ioc (0 : ℝ) 1, μ.real {x | s < G x} := by
    rw [Integrable.integral_eq_integral_meas_lt (iG μ) (.of_forall G0)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun s hs => hs.1) fun s hs => ?_
    have s1 : 1 < s := by
      by_contra hc
      exact hs.2 ⟨hs.1, not_lt.1 hc⟩
    have : {x | s < G x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (G1 x).trans s1.le
    rw [this, measureReal_empty]
  have mono (μ : Measure X) [IsProbabilityMeasure μ] :
      IntegrableOn (fun s => μ.real {x | s < G x}) (Ioc (0 : ℝ) 1) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun s => ?_)
    · refine (Antitone.measurable fun s s' hs => ?_).aestronglyMeasurable
      exact measureReal_mono fun x hx => lt_of_le_of_lt hs hx
    · rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have d : |∫ x, G x ∂μ - ∫ x, G x ∂ν| ≤ ε := by
    rw [lay μ, lay ν, ← integral_sub (mono μ) (mono ν), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε) (.of_forall fun s => ?_)).trans (by simp)
    exact h _ (measurableSet_lt measurable_const mG)
  have e (μ : Measure X) [IsProbabilityMeasure μ] : ∫ x, F x ∂μ = 2 * C * ∫ x, G x ∂μ - C := by
    have : F = fun x => 2 * C * G x - C := by
      ext x
      simp only [G]
      field_simp
      ring
    conv_lhs => rw [this]
    rw [integral_sub ((iG μ).const_mul _) (integrable_const _), integral_const_mul]
    simp
  rw [e μ, e ν, sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (by linarith)]
  gcongr

end TetrominoDeposition.Goe.Jump
