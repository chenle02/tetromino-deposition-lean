/-
Le Chen. L:goe-adjoint, part 1, for the reference field of T:goe-flat. Proofs of the
statements on one layer of the exponential model (part C1). Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.ExpLayerTarget
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Measure

namespace TetrominoDeposition.Goe.ExpLayer

/-! ### The inverse of a layer -/

/-- The layer has an exact inverse, and a common constant passes through. -/
theorem rowInverse : RowInverseTarget := by
  have one (W E : ℤ → ℝ) : down (up W E) (back W E) = W := by
    funext i; simp [down, back]
  have two (F G : ℤ → ℝ) : up (down F G) (fore F G) = F := by
    funext i; simp [up, fore]
  refine ⟨fun W E => ⟨one W E, ?_⟩, fun F G => ⟨two F G, ?_⟩, fun W E c => ?_⟩
  · funext i
    rw [fore, one]
    simp [up]
  · funext i
    rw [back, two]
    simp [down]
  · have h : up (fun i => W i + c) E = fun i => up W E i + c := by
      funext i
      simp only [up, max_add_add_right]
      ring
    refine ⟨h, ?_⟩
    funext i
    rw [back, h]
    simp only [back, min_add_add_right]
    ring

/-! ### The difference and the minimum of two exponentials -/

/-- The difference and the minimum. -/
def split (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - p.2, min p.1 p.2)

/-- The two numbers from their difference and their minimum. -/
def join (p : ℝ × ℝ) : ℝ × ℝ := (max 0 p.1 + p.2, max (-p.1) 0 + p.2)

lemma split_measurable : Measurable split := by unfold split; fun_prop

lemma join_measurable : Measurable join := by unfold join; fun_prop

lemma join_split (p : ℝ × ℝ) : join (split p) = p := by
  rcases le_total p.1 p.2 with h | h
  · ext <;> simp [join, split, h]
  · ext <;> simp [join, split, h]

lemma split_volume : MeasurePreserving split (volume.prod volume) (volume.prod volume) := by
  have s1 : MeasurePreserving (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) (volume.prod volume)
      (volume.prod volume) := measurePreserving_sub_prod volume volume
  have s2 : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 + min p.1 0)) (volume.prod volume)
      (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun w v => v + min w 0) (by fun_prop)
      (ae_of_all _ fun w => map_add_right_eq_self volume _)
  convert s2.comp s1 using 1
  funext p
  rcases le_total p.1 p.2 with h | h
  · ext <;> simp [split, h]
  · ext <;> simp [split, h]

/-- The density of the difference. -/
def diffDensity (ρ w : ℝ) : ENNReal :=
  ENNReal.ofReal (ρ * (1 - ρ) * Real.exp (-(ρ * max 0 w + (1 - ρ) * max (-w) 0)))

lemma density_split {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (p : ℝ × ℝ) :
    exponentialPDF ρ p.1 * exponentialPDF (1 - ρ) p.2 =
      diffDensity ρ (split p).1 * exponentialPDF 1 (split p).2 := by
  obtain ⟨u, v⟩ := p
  have h1' : 0 < 1 - ρ := by linarith
  by_cases hu : 0 ≤ u
  · by_cases hv : 0 ≤ v
    · have hm : 0 ≤ min u v := le_min hu hv
      simp only [split, diffDensity, exponentialPDF_of_nonneg hu, exponentialPDF_of_nonneg hv,
        exponentialPDF_of_nonneg hm]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e : Real.exp (-(ρ * u)) * Real.exp (-((1 - ρ) * v)) =
          Real.exp (-(ρ * max 0 (u - v) + (1 - ρ) * max (-(u - v)) 0)) *
            Real.exp (-(1 * min u v)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        rcases le_total u v with h | h
        · rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_left h]; ring
        · rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_right h]; ring
      linear_combination ρ * (1 - ρ) * e
    · have hm : min u v < 0 := min_lt_of_right_lt (not_le.1 hv)
      simp only [split, exponentialPDF_of_neg (not_le.1 hv), exponentialPDF_of_neg hm, mul_zero]
  · have hm : min u v < 0 := min_lt_of_left_lt (not_le.1 hu)
    simp only [split, exponentialPDF_of_neg (not_le.1 hu), exponentialPDF_of_neg hm, mul_zero,
      zero_mul]

lemma exp_probability {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (expMeasure r) :=
  isProbabilityMeasure_expMeasure hr

lemma pdf_measurable (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

lemma split_density {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    ((expMeasure ρ).prod (expMeasure (1 - ρ))).map split =
      (volume.withDensity (diffDensity ρ)).prod (expMeasure 1) := by
  have md : Measurable (diffDensity ρ) := by unfold diffDensity; fun_prop
  have mf : Measurable fun q : ℝ × ℝ => diffDensity ρ q.1 * exponentialPDF 1 q.2 :=
    (md.comp measurable_fst).mul ((pdf_measurable 1).comp measurable_snd)
  have d (r : ℝ) : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  rw [d, d, d, prod_withDensity (pdf_measurable _) (pdf_measurable _),
    prod_withDensity md (pdf_measurable _)]
  ext s hs
  rw [map_apply split_measurable hs, withDensity_apply _ (split_measurable hs),
    withDensity_apply _ hs, ← split_volume.setLIntegral_comp_preimage hs mf]
  exact lintegral_congr fun p => density_split h0 h1 p

lemma stepLaw_eq {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    stepLaw ρ = volume.withDensity (diffDensity ρ) := by
  have := exp_probability one_pos
  have e := congrArg (fun m => m.map Prod.fst) (split_density h0 h1)
  simp only [map_map measurable_fst split_measurable, map_fst_prod, measure_univ, one_smul] at e
  exact e

/-- **C1, first statement.** The difference and the minimum are independent. -/
theorem expSplit : ExpSplitTarget := by
  intro ρ h0 h1
  rw [stepLaw_eq h0 h1]
  exact split_density h0 h1

lemma split_preserving {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    MeasurePreserving split ((expMeasure ρ).prod (expMeasure (1 - ρ)))
      ((stepLaw ρ).prod (expMeasure 1)) := ⟨split_measurable, expSplit ρ h0 h1⟩

lemma join_preserving {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    MeasurePreserving join ((stepLaw ρ).prod (expMeasure 1))
      ((expMeasure ρ).prod (expMeasure (1 - ρ))) := by
  refine ⟨join_measurable, ?_⟩
  rw [← (split_preserving h0 h1).map_eq, map_map join_measurable split_measurable]
  have : join ∘ split = id := funext join_split
  rw [this, map_id]

lemma stepLaw_probability {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : IsProbabilityMeasure (stepLaw ρ) := by
  have := exp_probability h0
  have := exp_probability (sub_pos.2 h1)
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

end TetrominoDeposition.Goe.ExpLayer
