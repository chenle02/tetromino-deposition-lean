/-
Le Chen. L:jar-variance, T:line-variance. Chebyshev's interval and the common ancestor
estimate at the separations below the cutoff. Book, Chapter 13.
-/
module

public import TetrominoDeposition.LineVariance.LineLowerBound.VarianceTarget
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.LineVariance.LineLowerBound

open Graphical EveryJar

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- B is the full length of the closed interval. -/
lemma window {X : Ω → ℝ} (hX : MemLp X 2 P) {K : ℝ} (hk : 0 < K) :
    let B := K * √(1 + variance X P)
    ∃ a : ℝ, P.real {ω | X ω ∉ Icc a (a + B)} ≤ 4 / K^2 := by
  intro B
  let m := ∫ ω, X ω ∂P
  have hv := variance_nonneg X P
  have hb : 0 < B := by unfold B; positivity
  have hc : 0 < B/2 := by positivity
  refine ⟨m - B/2,?_⟩
  have hs : {ω | X ω ∉ Icc (m - B/2) (m - B/2 + B)} ⊆
      {ω | B/2 ≤ |X ω - m|} := by
    intro ω hw
    change B/2 ≤ |X ω - m|
    apply le_of_not_gt
    intro h
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    change X ω ∉ Icc (m - B/2) (m - B/2 + B) at hw
    exact hw ⟨by linarith,by linarith⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hX hc)
  rw [ENNReal.toReal_ofReal (div_nonneg hv (sq_nonneg _))] at h
  refine ((measureReal_mono (μ := P) hs).trans h).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), div_pow]
  unfold B
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  nlinarith [sq_nonneg K]

/-- Both constants are chosen from C6's constant alone. -/
lemma meeting_constants {C : ℝ} (hC : 0 < C) :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ε ≤ 1 ∧ C * (4/K^2 + ε*(1+K)^2) ≤ 1/4 := by
  let K := 1 + 32*C
  have hk : 0 < K := by unfold K; positivity
  have ha : C * (4/K^2) ≤ 1/8 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    unfold K
    nlinarith
  let W := 1 + 8*C*(1+K)^2
  have hw : 1 ≤ W := le_add_of_nonneg_right (by positivity)
  have hw' : 0 < W := zero_lt_one.trans_le hw
  have hb : C * (1/W * (1+K)^2) ≤ 1/8 := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hw']
    unfold W
    linarith
  refine ⟨K,1/W,hk,by positivity,(div_le_one hw').mpr hw,?_⟩
  rw [mul_add]
  linarith

lemma window_scale {t V K ε x : ℝ} (ht : 0 < t) (hv : 0 ≤ V) (hk : 0 < K)
    (hx : 0 ≤ x) (hx' : x ≤ ε*t/(1+V)) :
    x * (1 + K * √(1+V))^2 / t ≤ ε * (1+K)^2 := by
  have hs : 1 ≤ √(1+V) := (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith)
  have hu : 1 + K * √(1+V) ≤ (1+K) * √(1+V) := by linarith
  rw [div_le_iff₀ ht]
  calc
    _ ≤ x * ((1+K) * √(1+V))^2 := by gcongr
    _ = x * (1+V) * (1+K)^2 := by rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
    _ ≤ ε*t * (1+K)^2 :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hx') (sq_nonneg _)
    _ = _ := by ring

/-- The lower bound uses only the two failure estimates, even if the
ancestor event has only an outer measure available. -/
lemma common_event {E G : Set Ω} (he : P.real Eᶜ ≤ 1/4) (hg : P.real Gᶜ ≤ 1/4) :
    1/2 ≤ P.real (E ∩ G) := by
  have hs : (univ : Set Ω) ⊆ (E ∩ G) ∪ (Eᶜ ∪ Gᶜ) := by
    intro ω _
    by_cases hw : ω ∈ E
    · by_cases h : ω ∈ G
      · exact Or.inl ⟨hw,h⟩
      · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl hw)
  have h := (measureReal_mono (μ := P) hs).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [probReal_univ] at h
  linarith

end TetrominoDeposition.LineVariance.LineLowerBound
