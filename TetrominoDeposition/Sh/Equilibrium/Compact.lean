/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). Laws of pinned profiles whose gradients have
one common bound on their first absolute moments have a convergent subsequence. The limit is
pinned and keeps the bound. The box and its compactness are those of `Speed.AveragedTight`.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Speed.AveragedTight
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Equilibrium

open Graphical Speed

/-- The laws of pinned profiles with first gradient moments at most B. -/
def Moderate (B : ℝ≥0) : Set (ProbabilityMeasure (Profile ℝ)) :=
  {μ | (∀ᵐ p ∂(μ : Measure (Profile ℝ)), p 0 = 0) ∧
    ∀ j : ℤ, ∫⁻ p, ‖grad p j‖ₑ ∂(μ : Measure (Profile ℝ)) ≤ B}

lemma grad_continuous (j : ℤ) : Continuous fun p : Profile ℝ => grad p j :=
  (continuous_apply (j + 1)).sub (continuous_apply j)

/-- Outside the box a gradient exceeds its level, and Markov's bound is summed over the sites. -/
lemma moderate_tight (B : ℝ≥0) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (Profile ℝ)) : Measure (Profile ℝ)) |
      μ ∈ Moderate B} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℤ
  set c : ℕ → ℝ≥0 := fun k => (B + 1) / min (δ k) (δ (-(k : ℤ)))
  have hm (k : ℕ) : 0 < min (δ k) (δ (-(k : ℤ))) := lt_min (hδ _) (hδ _)
  have hc (k : ℕ) : 0 < c k := div_pos (by positivity) (hm k)
  have hcδ (j : ℤ) : (B : ℝ≥0∞) / c j.natAbs ≤ δ j := by
    have hj : min (δ j.natAbs) (δ (-(j.natAbs : ℤ))) ≤ δ j := by
      rcases Int.natAbs_eq j with h | h
      · exact (min_le_left _ _).trans (by rw [← h])
      · exact (min_le_right _ _).trans (by rw [← h])
    rw [← ENNReal.coe_div (hc _).ne', ENNReal.coe_le_coe, div_le_iff₀ (hc _)]
    calc B ≤ B + 1 := le_self_add
      _ = min (δ j.natAbs) (δ (-(j.natAbs : ℤ))) * c j.natAbs :=
        (mul_div_cancel₀ _ (hm _).ne').symm
      _ ≤ δ j * c j.natAbs := by gcongr
  refine ⟨boxSet fun k => (c k : ℝ), boxSet_compact fun k => (c k).2, ?_⟩
  rintro _ ⟨μ, ⟨h0, hB⟩, rfl⟩
  have hsub : (boxSet fun k => (c k : ℝ))ᶜ ⊆
      {p : Profile ℝ | ¬ p 0 = 0} ∪ ⋃ j : ℤ, {p | (c j.natAbs : ℝ≥0∞) ≤ ‖grad p j‖ₑ} := by
    intro p hp
    by_contra hn
    rw [mem_union, not_or, mem_iUnion, not_exists] at hn
    refine hp ⟨not_not.1 hn.1, mem_iInter.2 fun j => ?_⟩
    have h : ‖grad p j‖ₑ < (c j.natAbs : ℝ≥0∞) := not_le.1 (hn.2 j)
    rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at h
    exact (NNReal.coe_lt_coe.2 h).le
  calc (μ : Measure (Profile ℝ)) (boxSet fun k => (c k : ℝ))ᶜ
      ≤ (μ : Measure (Profile ℝ)) {p | ¬ p 0 = 0} +
          ∑' j : ℤ, (μ : Measure (Profile ℝ)) {p | (c j.natAbs : ℝ≥0∞) ≤ ‖grad p j‖ₑ} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_iUnion_le _)))
    _ = ∑' j : ℤ, (μ : Measure (Profile ℝ)) {p | (c j.natAbs : ℝ≥0∞) ≤ ‖grad p j‖ₑ} := by
        rw [ae_iff.1 h0, zero_add]
    _ ≤ ∑' j : ℤ, (δ j : ℝ≥0∞) := tsum_le_tsum fun j =>
        (meas_ge_le_lintegral_div (grad_continuous j).measurable.eNorm.aemeasurable
          (ENNReal.coe_ne_zero.2 (hc _).ne') ENNReal.coe_ne_top).trans
          ((ENNReal.div_le_div_right (hB j) _).trans (hcδ j))
    _ ≤ ε := hsum.le

/-- The bound and the pin pass to limits in law. -/
lemma moderate_limit {B : ℝ≥0} {μ : ℕ → ProbabilityMeasure (Profile ℝ)}
    {ν : ProbabilityMeasure (Profile ℝ)} (hμ : ∀ n, μ n ∈ Moderate B)
    (h : Tendsto μ atTop (𝓝 ν)) : ν ∈ Moderate B := by
  constructor
  · have hcl : IsClosed {p : Profile ℝ | p 0 = 0} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have h1 (n : ℕ) : (μ n : Measure (Profile ℝ)) {p | p 0 = 0} = 1 :=
      (prob_compl_eq_zero_iff hcl.measurableSet).1 (ae_iff.1 (hμ n).1)
    have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hcl
    simp only [h1, limsup_const] at h2
    exact ae_iff.2 ((prob_compl_eq_zero_iff hcl.measurableSet).2 (le_antisymm prob_le_one h2))
  · intro j
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (f := fun p : Profile ℝ => |grad p j|)
      (continuous_abs.comp (grad_continuous j)) (fun p => abs_nonneg _) fun G hG =>
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG) |> fun k => ?_
    simp only [← Real.eNorm_eq_ofReal_abs] at k
    refine k.trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans ((hμ n).2 j)

/-- Prokhorov: a sequence of such laws converges along a subsequence to such a law. -/
theorem moderate_subseq {B : ℝ≥0} {μ : ℕ → ProbabilityMeasure (Profile ℝ)}
    (hμ : ∀ n, μ n ∈ Moderate B) :
    ∃ ν ∈ Moderate B, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  obtain ⟨ν, -, φ, hφ, h⟩ := (isCompact_closure_of_isTightMeasureSet
    (moderate_tight B)).tendsto_subseq fun n => subset_closure (hμ n)
  exact ⟨ν, moderate_limit (fun n => hμ (φ n)) h, φ, hφ, h⟩

end TetrominoDeposition.Sh.Equilibrium
