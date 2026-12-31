/-
Le Chen. Sum of the gains against one lead event. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.TallyBase

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

variable {μ : Measure AxisZ} [IsProbabilityMeasure μ]

lemma tally_centered_integrable {E : Set AxisZ} (hE : MeasurableSet E) :
    Integrable (centered μ E) μ :=
  ((integrable_const _).indicator hE).sub (integrable_const _)

lemma tally_covariance (Y : Set AxisZ) {E : Set AxisZ} (hE : MeasurableSet E) :
    (∫ X in Y, centered μ E X ∂μ) = μ.real (E ∩ Y) - μ.real E * μ.real Y := by
  unfold centered
  rw [integral_sub ((integrable_const _).indicator hE) (integrable_const _),
    setIntegral_indicator hE,inter_comm Y E,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_comm]

lemma tally_gain {ι : Type} (I : Finset ι) (Y : Set AxisZ) (V E : ι → Set AxisZ)
    {p t δ : ℝ} (ht : 0 < t) (he : ∀ i ∈ I, MeasurableSet (E i))
    (hramp : ∀ i ∈ I, p * μ.real (V i \ Y) ≤ μ.real (E i ∩ Y) - μ.real (E i) * μ.real Y)
    (htail : μ.real {X | t ≤ ∑ i ∈ I, centered μ (E i) X} ≤ δ) :
    p * (∑ i ∈ I, μ.real (V i \ Y)) ≤ t * μ.real Y + (I.card : ℝ) * δ := by
  let f := fun X => ∑ i ∈ I, centered μ (E i) X
  have hi (i) (h : i ∈ I) := tally_centered_integrable (μ := μ) (he i h)
  have hall (X : AxisZ) : f X ≤ (I.card : ℝ) := by
    refine (Finset.sum_le_sum (s := I) (fun i _ =>
      (le_abs_self _).trans (abs_centered_le μ (E i) X))).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  calc
    _ ≤ ∫ X in Y, f X ∂μ := by
      unfold f
      rw [Finset.mul_sum,integral_finsetSum _ (fun i h => (hi i h).integrableOn)]
      refine Finset.sum_le_sum fun i h => ?_
      rw [tally_covariance _ (he i h)]
      exact hramp i h
    _ ≤ t * μ.real Y + I.card * μ.real {X | t ≤ f X} :=
      tally_cap _ _ ht.le (Nat.cast_nonneg _) (integrable_finsetSum _ hi) hall
        (Eventually.of_forall fun _ h => le_of_not_ge h)
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _))

end TetrominoDeposition.Shells.Diameter
