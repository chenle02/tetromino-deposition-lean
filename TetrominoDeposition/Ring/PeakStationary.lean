/-
Le Chen. The maximum increments in the stationary process. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.PeakStep
public import TetrominoDeposition.Ring.LagSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {π : Measure (Surface L)}

lemma fitting_letters (ha : Admissible L μ) (π : Measure (Surface L)) [IsProbabilityMeasure π] :
    ∀ᵐ p ∂π.prod (streamLaw L μ), ∀ i, Landing.width (p.2 i).2 < L := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ((stream_iid L μ).fits_ae ha)] with p hp i
  exact hp (i+1) _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_self i),rfl⟩)

lemma delta_bounds (ha : Admissible L μ) (π : Measure (Surface L)) [IsProbabilityMeasure π]
    (i : ℕ) : ∀ᵐ p ∂π.prod (streamLaw L μ), 0 ≤ delta i p ∧ delta i p ≤ 4 := by
  filter_upwards [fitting_letters ha π] with p hp using bump_bounds (a := p.2 i) (hp i) _

lemma delta_l2 (ha : Admissible L μ) (π : Measure (Surface L)) [IsProbabilityMeasure π]
    (i : ℕ) : MemLp (delta i) 2 (π.prod (streamLaw L μ)) := by
  refine (memLp_const (4:ℝ) (p := 2)).mono' (delta_meas i).aestronglyMeasurable ?_
  filter_upwards [delta_bounds ha π i] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg hp.1]
  exact hp.2

lemma delta_shift (ha : Admissible L μ) (π : Measure (Surface L)) [IsProbabilityMeasure π]
    (i : ℕ) : delta (i+1) =ᵐ[π.prod (streamLaw L μ)] (delta i ∘ stepStream) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (((stream_iid L μ).later 1).fits_ae ha)] with p hp
  rw [comp_apply,delta,delta,evolve_step p i (hp i)]
  change bump _ (p.2 (i+1)) = bump _ (p.2 (1+i))
  rw [Nat.add_comm i]

lemma delta_mean (ha : Admissible L μ) [IsProbabilityMeasure π] (hs : Stationary μ π) (i : ℕ) :
    (∫ p, delta i p ∂π.prod (streamLaw L μ)) = ∫ p, delta 0 p ∂π.prod (streamLaw L μ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (integral_congr_ae (delta_shift ha π i)).trans
      (((step_preserving hs).hasLaw.integral_comp (delta_meas i).aestronglyMeasurable).trans ih)

lemma peakSum_mean (ha : Admissible L μ) [IsProbabilityMeasure π] (hs : Stationary μ π) (n : ℕ) :
    (∫ p, peakSum n p ∂π.prod (streamLaw L μ)) =
      n * ∫ p, delta 0 p ∂π.prod (streamLaw L μ) := by
  simp only [peakSum,Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ => (delta_l2 ha π i).integrable one_le_two)]
  simp only [delta_mean ha hs,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end TetrominoDeposition.Ring
