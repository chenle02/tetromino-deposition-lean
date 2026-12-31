/-
Le Chen. The launch-count rate and the area contribution. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.EndpointMean
public import TetrominoDeposition.Ring.VarianceDistance
public import TetrominoDeposition.Ring.AreaGain
public import TetrominoDeposition.Ring.EquilibriumClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {π : Measure (Surface L)} [IsProbabilityMeasure π]

lemma width_area_order (ha : Admissible L μ) :
    meanArea μ / (L:ℝ) ≤ launchSpeed L μ ∧
    meanWidth μ ^ 2 / (L:ℝ) ≤ meanArea μ ^ 2 / (L:ℝ) ∧
    meanArea μ ^ 2 / (L:ℝ) ≤ (L:ℝ) * launchSpeed L μ ^ 2 := by
  have h₀ : 0 ≤ meanWidth μ := integral_nonneg fun _ => Nat.cast_nonneg _
  have h₁ : meanWidth μ ≤ meanArea μ :=
    integral_mono Integrable.of_finite Integrable.of_finite
      (fun g => Nat.cast_le.mpr (width_le_area g))
  have h₂ : meanArea μ / (L:ℝ) ≤ launchSpeed L μ := area_le_launchSpeed ha (stream_iid L μ)
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  refine ⟨h₂,div_le_div_of_nonneg_right (pow_le_pow_left₀ h₀ h₁ _) hl.le,?_⟩
  rw [div_le_iff₀ hl]
  exact (pow_le_pow_left₀ (h₀.trans h₁) ((div_le_iff₀ hl).mp h₂) 2).trans_eq (by ring)

lemma lagRate_nonneg (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (hs : Stationary μ π) : 0 ≤ lagRate (π.prod (streamLaw L μ)) delta :=
  ge_of_tendsto (peakSum_limit ha hp hs)
    (Eventually.of_forall fun _ => div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))

lemma origin_rate (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (hs : Stationary μ π) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → Stream L} (h : IID P (letterLaw L μ) Z) :
    CountRate P Z (launchSpeed L μ) (lagRate (π.prod (streamLaw L μ)) delta)
      (1 + 8 * rangeBound L μ) := by
  refine ⟨fun n => ⟨height_columns ha h n 0,?_⟩,?_⟩
  · unfold originColumn
    rw [column_expectation ha h,← drift_eq ha hp hs]
    exact mean_error ha hp hs n
  · have hg (n : ℕ) : MemLp (peakSum n) 2 (π.prod (streamLaw L μ)) :=
      sum_columns_l2 (delta_l2 ha π) n
    have ht := variance_transfer (F := flatSite) (G := peakSum)
      tendsto_natCast_atTop_atTop (endpoint_mean_square ha hp hs)
      (flatSite_l2 ha π) hg (peakSum_limit ha hp hs) (lagRate_nonneg ha hp hs)
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    have hm := (height_columns ha (stream_iid L μ) n 0).aemeasurable
    congr 1
    exact (measurePreserving_snd.variance_fun_comp hm).trans
      ((h.stream.measurePreserving h.1).variance_fun_comp hm).symm

theorem countHeightRate.{u} : CountHeightRate.{u} := by
  intro L _ μ _ ha hp
  obtain ⟨π,hs,_⟩ := invariant_exists ha hp
  have : IsProbabilityMeasure π := hs.1.1
  obtain ⟨ha₁,ha₂,ha₃⟩ := width_area_order ha
  exact ⟨ha₁,ha₂,ha₃,_,_,lagRate_nonneg ha hp hs,by unfold rangeBound; positivity,
    fun _ _ _ _ _ h => origin_rate ha hp hs h⟩

end TetrominoDeposition.Ring
