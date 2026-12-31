/-
Le Chen. Real probabilities of countable disjoint choices. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ClockEvent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

variable {ι : Type*} [Countable ι] {P : Measure Ω} [IsFiniteMeasure P] {A : ι → Set Ω}

lemma real_partition (hd : Pairwise (Disjoint on A)) (hm : ∀ i, NullMeasurableSet (A i) P) :
    HasSum (fun i => P.real (A i)) (P.real (⋃ i, A i)) := by
  have he := measure_iUnion₀ (fun i j h => (hd h).aedisjoint) hm
  have ht : ∑' i, P (A i) ≠ ⊤ := he ▸ measure_ne_top _ _
  have hs := ENNReal.summable_toReal ht
  unfold Measure.real
  rw [he,ENNReal.tsum_toReal_eq (fun i => measure_ne_top P (A i))]
  exact hs.hasSum

lemma real_cover {D : Set Ω} {b : ι → ℝ} {B : ℝ}
    (hd : ∀ᵐ ω ∂P, ω ∈ D → ∃ i, ω ∈ A i)
    (ha : ∀ i, P.real (A i) ≤ b i) (hb : HasSum b B) : P.real D ≤ B := by
  have hs := Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ha hb.summable
  have he : ∑' i, P (A i) ≠ ⊤ :=
    by
      have h := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
      simp only [ofReal_measureReal (measure_ne_top P _)] at h
      rw [← h]
      exact ENNReal.ofReal_ne_top
  refine le_trans (b := ∑' i, P.real (A i)) ?_ ((hs.tsum_le_tsum ha hb.summable).trans hb.tsum_eq.le)
  unfold Measure.real
  rw [← ENNReal.tsum_toReal_eq (fun i => measure_ne_top P (A i))]
  refine ENNReal.toReal_mono he (le_trans (measure_mono_ae ?_) (measure_iUnion_le A))
  filter_upwards [hd] with ω h hω
  exact mem_iUnion.mpr (h hω)

lemma reads_disjointed {Y : Ω → ClockField} {D : ℕ → Set Ω}
    (h : ∀ i, X.Reads Y (D i)) (n : ℕ) : X.Reads Y (disjointed D n) := by
  rw [disjointed_eq_inter_compl]
  refine (h n).inter ?_
  have hm := reads_iUnion (S := fun j : Set.Iio n => D j) (fun j => h j)
  rw [show (⋂ j < n, (D j)ᶜ) = (⋃ j : Set.Iio n, D j)ᶜ by ext; simp]
  exact hm.compl

end Diagram

end TetrominoDeposition.Ages
