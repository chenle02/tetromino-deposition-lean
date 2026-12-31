/-
Le Chen. Mixing the count transitions at an independent Poisson count. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.CountCoupling
public import TetrominoDeposition.Ring.StationaryCounts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {π : Measure (Surface L)}

lemma count_masses (r : Time) : (∑' n : ℕ, poissonMeasure r {n}) = 1 := by
  have hd : Pairwise (Disjoint on fun n : ℕ => ({n} : Set ℕ)) := by
    intro i j hij
    exact disjoint_singleton.mpr hij
  rw [← measure_iUnion hd measurableSet_singleton,show (⋃ n : ℕ, {n}) = univ by ext; simp,
    measure_univ]

lemma time_apply (t : Time) (π : Measure (Surface L)) {D : Set (Surface L)}
    (hd : MeasurableSet D) :
    timeTransition μ t π D = ∑' n, poissonMeasure (L*t) {n} * countTransition μ n π D := by
  simp only [timeTransition,Measure.sum_apply _ hd,smul_apply,smul_eq_mul]

instance time_probability (μ : Measure Mark) [IsProbabilityMeasure μ] (t : Time)
    (π : Measure (Surface L)) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (timeTransition μ t π) := by
  constructor
  simp only [time_apply _ _ MeasurableSet.univ,measure_univ,mul_one,count_masses]

lemma time_real (t : Time) (π : Measure (Surface L)) [IsProbabilityMeasure π]
    {D : Set (Surface L)} (hd : MeasurableSet D) :
    (timeTransition μ t π).real D =
      ∫ n, (countTransition μ n π).real D ∂poissonMeasure (L*t) := by
  rw [measureReal_def,time_apply t π hd,ENNReal.tsum_toReal_eq
    (fun _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    integral_poissonMeasure]
  refine tsum_congr fun n => ?_
  rw [ENNReal.toReal_mul,← measureReal_def,poissonMeasure_real_singleton]
  rfl

lemma Stationary.time (ha : Admissible L μ) (hs : Stationary μ π) :
    TimeStationary μ π := by
  refine ⟨hs.1,fun t => Measure.ext fun D hd => ?_⟩
  rw [time_apply t π hd]
  simp_rw [hs.count ha]
  rw [ENNReal.tsum_mul_right,count_masses,one_mul]

lemma count_mass_bdd (μ : Measure Mark) [IsProbabilityMeasure μ] (π : Measure (Surface L))
    [IsProbabilityMeasure π] (D : Set (Surface L)) (n : ℕ) :
    0 ≤ (countTransition μ n π).real D ∧ (countTransition μ n π).real D ≤ 1 :=
  ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩

end TetrominoDeposition.Ring
