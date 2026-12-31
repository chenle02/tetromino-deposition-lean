/-
Le Chen. T:sh-order. The path choices of V2 of P:sh-variance, on the scale of the inverse
equation, with one set of constants for the choices and for the two tails.
-/
module

public import TetrominoDeposition.Sh.InverseScale.RuleMean
public import TetrominoDeposition.Sh.InverseScale.Model
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.InverseScale

open Graphical Cell

universe u

attribute [local instance] wordSpace

section Constants

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {v C C' c c' t₀ t₁ B : ℝ} {b : ℝ → ℝ} {t : Time}

omit [IsProbabilityMeasure P] in
/-- The two tails with worse constants. -/
lemma tails_mono (hT : AnchorInverseTails P N v b C c t₀) (hC : C ≤ C') (hc : c' ≤ c)
    (hC' : 0 ≤ C') (ht : t₀ ≤ t₁) : AnchorInverseTails P N v b C' c' t₁ := by
  intro T hT' s hs z hz
  have key : C * Real.exp (-(c * z)) ≤ C' * Real.exp (-(c' * z)) := by
    refine mul_le_mul hC (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hC'
    have := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ z)
    linarith
  obtain ⟨h₁, h₂⟩ := hT T (ht.trans hT') s hs z hz
  exact ⟨fun J hJ => ⟨(h₁ J hJ).1, (h₁ J hJ).2.trans key⟩,
    fun y => ⟨(h₂ y).1, (h₂ y).2.trans key⟩⟩

lemma cost_nonneg (hB : 0 ≤ B) (v : ℝ) (t : Time) (w : List ℤ) : 0 ≤ cost B v t w := by
  unfold cost
  have : 0 ≤ max ((t : ℝ) * v - reward 1 w) 0 := le_max_right _ _
  positivity

omit [IsProbabilityMeasure P] in
/-- The input is integrable, since the cost has an exponential moment. -/
lemma sum_int {W : Ω → List ℤ} (hW : Measurable W) (hB : 0 < B) (hc : 0 < c)
    (h : Integrable (fun ω => Real.exp (c * cost B v t (W ω))) P) :
    Integrable (fun ω => ((W ω).sum : ℝ)) P := by
  have hm : Measurable fun ω => ((W ω).sum : ℝ) :=
    (measurable_from_top (f := fun w : List ℤ => (w.sum : ℝ))).comp hW
  refine (h.const_mul (B ^ 2 / c)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have h₁ : |((W ω).sum : ℝ)| / B ^ 2 ≤ cost B v t (W ω) := by
    unfold cost
    have : 0 ≤ max ((t : ℝ) * v - reward 1 (W ω)) 0 := le_max_right _ _
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : c * cost B v t (W ω) ≤ Real.exp (c * cost B v t (W ω)) := by
    linarith [Real.add_one_le_exp (c * cost B v t (W ω))]
  rw [Real.norm_eq_abs]
  calc |((W ω).sum : ℝ)| = B ^ 2 / c * (c * (|((W ω).sum : ℝ)| / B ^ 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h₁ hc.le).trans h₂) (by positivity)

omit [IsProbabilityMeasure P] in
/-- A smaller rate in the exponential moment. -/
lemma exp_mono {W : Ω → List ℤ} (hW : Measurable W) (hB : 0 ≤ B) (hc : c' ≤ c)
    (h : Integrable (fun ω => Real.exp (c * cost B v t (W ω))) P) :
    Integrable (fun ω => Real.exp (c' * cost B v t (W ω))) P ∧
      ∫ ω, Real.exp (c' * cost B v t (W ω)) ∂P ≤ ∫ ω, Real.exp (c * cost B v t (W ω)) ∂P := by
  have hm : Measurable fun ω => Real.exp (c' * cost B v t (W ω)) :=
    (measurable_from_top (f := fun w : List ℤ => Real.exp (c' * cost B v t w))).comp hW
  have hle (ω : Ω) : Real.exp (c' * cost B v t (W ω)) ≤ Real.exp (c * cost B v t (W ω)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (cost_nonneg hB v t _))
  have hi := h.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hle ω)
  exact ⟨hi, integral_mono hi h hle⟩

end Constants

/-- The inverse scale, the two tails and the path choices, with common constants. -/
theorem chosen_exist (hI : Scales.Inputs.{u}) (hQ : Scales.FlatPathTest.{u})
    (hV : AnchorSpatialMoments.{u}) :
    ∃ (g b : ℝ → ℝ) (ν : Measure (Profile ℝ)), Speed.{u} g ∧ AnchorInverse g b ∧
      AnchorAttains.{u} 0 ν ∧ AnchorGain.{u} (g 0) ν ∧ CommonPast.{u} 0 ν ∧
      ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < t₀ ∧
        (∃ κ : ℝ, 0 ≤ κ ∧
          AnchorChosenPaths.{u} (fun t dir p => pick (κ * b t) t dir p.1) (g 0) b C c t₀) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          anchorSpeed P N = g ∧ AnchorInverseTails P N (g 0) b C c t₀ := by
  obtain ⟨g, L, ν, hg, hm⟩ := model_exists hI.2.1 hI.2.2.2
  obtain ⟨c₀, -, C₀, -, -, -, hC₀, hF, hP, -⟩ := hV.1
  have hb := anchorInverse hg
  generalize PhysicalScale.invScale g = b at hb
  obtain ⟨C, c, t₀, hC, hc, ht₀, H⟩ := inverse_tails hI hQ hg hm hb hC₀ hF hP
  obtain ⟨_, _, _, K, _, _, _, hK, HK⟩ := allow_le hI hQ hg hm hC₀ hF hP
  obtain ⟨η, Q, _, _, hη, hQ0, _, _, hQ'⟩ := hQ hI g L ν hm
  obtain ⟨ε, A, hε, hA, HA⟩ := spread_prob hI hg hC₀ hF hη.1 hQ0 hK
    (fun r hr S hS l hl hT => (hQ' r hr S hS l hl hT).2)
  obtain ⟨κ, d, hκ, hd, Hd⟩ :=
    gap_mean hI.1 hg hε (by linarith : 0 < A) (half_pos hη.1) (C := C) hc
  obtain ⟨C₁, c₁, hC₁, hc₁, He⟩ := cost_exp.{u} hC hc hκ
  obtain ⟨T, hT⟩ := eventually_atTop.1 (tendsto_atTop.1 hb.2.2.2.1 A)
  set c₂ := min c (min c₁ (d / 2)) with hc₂
  have c₂0 : 0 < c₂ := lt_min hc (lt_min hc₁ (half_pos hd))
  set t₂ := max t₀ (max T 1) with ht₂
  refine ⟨g, b, ν, hg, hb, hm.attains, hm.gain, hm.past, max C C₁, c₂, t₂,
    lt_max_of_lt_left hC, c₂0, lt_max_of_lt_left ht₀, ?_, fun Ω _ P _ N h =>
      ⟨(hg.speed Ω P N h).1, tails_mono (H Ω P N h) (le_max_left _ _) (min_le_left _ _)
        (hC.le.trans (le_max_left _ _)) (le_max_left _ _)⟩⟩
  refine ⟨κ, hκ, fun t ht => ⟨fun dir w =>
    measurable_fst (pick_meas (κ * b t) t dir w), ?_⟩⟩
  intro Ω _ P _ N h a y μ word Z Q' B W
  have h₀ : t₀ ≤ (t : ℝ) := (le_max_left _ _).trans ht
  have h₁ : A ≤ b t := hT t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
  have h₂ : (1 : ℝ) ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have B1 : 1 ≤ b t := by linarith
  have B0 : 0 < b t := by linarith
  have hA' : 0 ≤ κ * b t := by positivity
  have hT' := H Ω P N h
  have same (dir : Bool) := word_same h (κ * b t) a t y dir
    (bernoulliMeasure true false unitInterval.half)
  have mp (dir : Bool) : Measurable fun ω => pick (κ * b t) t dir (N ω) :=
    (pick_measurable _ t dir).comp h.1
  have ex (dir : Bool) := He Ω P N (g 0) b t₀ t dir h hT' h₀ B0
  have iZ (dir : Bool) := sum_int (mp dir) B0 hc₁ (ex dir).1
  have sameZ (dir : Bool) := (same dir).comp
    (measurable_from_top (f := fun w : List ℤ => (w.sum : ℝ)))
  have eZ (dir : Bool) : ∫ p, (Z dir p : ℝ) ∂μ =
      ∫ ω, ((pick (κ * b t) t dir (N ω)).sum : ℝ) ∂P := (sameZ dir).integral_eq
  have hroot := (hb.1 t (by linarith)).2.1
  have hprob := HA Ω P N h t (b t) (by exact_mod_cast h₂) h₁ hroot
    (HK Ω P N h t (b t) (by exact_mod_cast h₂) B1 hroot).2
  have hgap := Hd Ω P N h b t₀ t hT' h₀ B1 hprob (iZ true) (iZ false)
  have hopp := mean_opposite h hA' t
  have hW : c₂ * W ≤ d / 2 * W :=
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _)
  have hgap : d * W ≤ _ := hgap
  refine ⟨?_, fun dir => (sameZ dir).integrable_iff.mpr (iZ dir), ?_, ?_, fun dir => ?_⟩
  · rw [ae_all_iff]
    intro dir
    exact (measurePreserving_fst (μ := P)
      (ν := bernoulliMeasure true false unitInterval.half)).quasiMeasurePreserving.ae
        (word_moves h hA' a t y dir)
  · rw [eZ]
    linarith
  · rw [eZ]
    linarith
  · have sE := (same dir).comp (measurable_from_top
      (f := fun w : List ℤ => Real.exp (c₂ * cost (b t) (g 0) t w)))
    obtain ⟨i, le⟩ := exp_mono (c' := c₂) (mp dir) B0.le
      ((min_le_right _ _).trans (min_le_left _ _)) (ex dir).1
    exact ⟨sE.integrable_iff.mpr i, sE.integral_eq.trans_le
      (le.trans ((ex dir).2.trans (le_max_right _ _)))⟩

end TetrominoDeposition.Sh.InverseScale
