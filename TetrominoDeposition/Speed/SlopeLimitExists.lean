/-
Le Chen. The existence half of clause (d), `LocalLimits`: a `SlopeLimit` exists at every
slope. The averaged laws μ_{n+1} are tight (`avg_tight`); by Prokhorov a subsequence converges
in distribution; the limit is pinned and its integrals of bounded continuous functions are the
limits of the time averages (`avg_integral`). Book, Chapter 14 (M9).
We follow S. Chatterjee, Existence of stationary ballistic deposition on the infinite lattice
(2023), in obtaining an invariant law by averaging over time.
-/
module

public import TetrominoDeposition.Speed.AveragedTight
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter BoundedContinuousFunction
open scoped ENNReal Topology

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- μ_T at T = n + 1, as a probability measure. -/
def avgSeq (u : ℝ) (n : ℕ) : ProbabilityMeasure (Profile ℝ) :=
  ⟨avgLaw X u ((n:ℝ) + 1), avgLaw_prob X u (by positivity)⟩

lemma avgSeq_tight (u : ℝ) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (Profile ℝ)) : Measure (Profile ℝ)) |
      μ ∈ range (avgSeq X u)} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun μ _ => htop ▸ le_top⟩
  obtain ⟨K, hK, hb⟩ := avg_tight X u (ENNReal.toReal_pos hε.ne' htop)
  refine ⟨K, hK, ?_⟩
  rintro μ ⟨ν, ⟨n, rfl⟩, rfl⟩
  rw [← ENNReal.ofReal_toReal htop]
  exact hb _ (by positivity)

/-- A bounded continuous function with an explicit bound. -/
def bddOf (F : Profile ℝ → ℝ) (hF : Continuous F) (M : ℝ) (hM : ∀ P, |F P| ≤ M) :
    Profile ℝ →ᵇ ℝ :=
  mkOfBound ⟨F, hF⟩ (2 * M) fun x y => by
    rw [Real.dist_eq]
    have h1 := abs_le.1 (hM x)
    have h2 := abs_le.1 (hM y)
    exact abs_le.2 ⟨by simp only [ContinuousMap.coe_mk]; linarith,
      by simp only [ContinuousMap.coe_mk]; linarith⟩

/-- The existence half of `LocalLimits`. -/
theorem slopeLimit_exists (u : ℝ) : ∃ ν, SlopeLimit X u ν := by
  haveI := X.prob
  obtain ⟨ν, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet
    (avgSeq_tight X u)).tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have hint := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
  set T : ℕ → ℝ := fun k => (φ k : ℝ) + 1 with hT_def
  have hT (k : ℕ) : 0 < T k := by positivity
  have hTt : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hform (F : Profile ℝ → ℝ) (hF : Continuous F) (M : ℝ) (hM : ∀ P, |F P| ≤ M) (k : ℕ) :
      ∫ P, bddOf F hF M hM P ∂((avgSeq X u ∘ φ) k : Measure (Profile ℝ)) =
        (∫ t in Icc 0 (T k), ∫ ω, F (slopeProfile X u t ω) ∂X.law) / T k :=
    avg_integral X u (hT k) hF.measurable hM
  refine ⟨(ν : Measure (Profile ℝ)), inferInstance, ?_, T, hT, hTt, ?_⟩
  · set F0 : Profile ℝ → ℝ := fun P => min 1 |P 0| with hF0
    have hc : Continuous F0 := continuous_const.min (continuous_abs.comp (continuous_apply 0))
    have hn (P : Profile ℝ) : 0 ≤ F0 P := le_min zero_le_one (abs_nonneg _)
    have hb (P : Profile ℝ) : |F0 P| ≤ 1 := by
      rw [abs_of_nonneg (hn P)]; exact min_le_left _ _
    have hzero (k : ℕ) :
        ∫ P, bddOf F0 hc 1 hb P ∂((avgSeq X u ∘ φ) k : Measure (Profile ℝ)) = 0 := by
      rw [hform F0 hc 1 hb k]
      simp [hF0, slopeProfile_zero]
    have hν : ∫ P, F0 P ∂(ν : Measure (Profile ℝ)) = 0 := by
      have h := hint (bddOf F0 hc 1 hb)
      simp only [hzero] at h
      exact tendsto_nhds_unique h tendsto_const_nhds
    have hae := (integral_eq_zero_iff_of_nonneg hn (Integrable.of_bound
      hc.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun P => by
        rw [Real.norm_eq_abs]; exact hb P))).1 hν
    filter_upwards [hae] with P hP
    simp only [hF0, Pi.zero_apply] at hP
    rcases min_choice (1:ℝ) |P 0| with h | h
    · rw [h] at hP; norm_num at hP
    · rw [h] at hP; exact abs_eq_zero.1 hP
  · intro F hF hbd _
    obtain ⟨M, hM⟩ := hbd
    intro f
    refine ⟨fun n => avg_integrableOn X u (T n) hF.measurable hM, ?_⟩
    exact (hint (bddOf F hF M hM)).congr fun k => hform F hF M hM k

end TetrominoDeposition.Speed
