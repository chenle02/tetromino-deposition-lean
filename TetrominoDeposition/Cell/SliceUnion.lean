/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.FindSlice
public import TetrominoDeposition.Cell.SumRecords

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {r m i : ℕ} {y j : ℤ} {u b : ℝ}

lemma regular_subset (h : Clocks P N) :
    ∃ C : Set Ω, MeasurableSet C ∧ (∀ᵐ ω ∂P, ω ∈ C) ∧ ∀ ω ∈ C, regular (N ω) := by
  obtain ⟨D,hd,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (regular_ae h))
  refine ⟨Dᶜ,hm.compl,ae_iff.mpr ?_,fun ω hω => by_contradiction fun hr => hω (hd hr)⟩
  simpa using hz

lemma sum_slices {I : Type} [Countable I] {C E G : Set Ω} {F : I → Set Ω}
    (hc : MeasurableSet C) (ha : ∀ᵐ ω ∂P, ω ∈ C) (hg : MeasurableSet G)
    (hf : ∀ i, MeasurableSet (F i)) (hs : E ∩ C ⊆ ⋃ i, F i)
    (hd : ∀ i j, ∀ ω ∈ C, ω ∈ F i → ω ∈ F j → i = j)
    {c : ℝ} (hp : 0 ≤ c) (h : ∀ i, c * P.real (F i) ≤ P.real (F i ∩ G)) :
    c * P.real E ≤ P.real G := by
  have he (A : Set Ω) : P.real A = P.real (A ∩ C) := by
    apply measureReal_congr
    filter_upwards [ha] with ω hω
    simp [hω]
  have hle : P.real E ≤ P.real (⋃ i, F i ∩ C) := by
    rw [he E,← iUnion_inter]
    exact measureReal_mono fun _ h => ⟨hs h,h.2⟩
  refine le_trans (mul_le_mul_of_nonneg_left hle hp) (le_trans
    (compare_union _ G (fun i => (hf i).inter hc) hg ?_ hp ?_)
    (measureReal_mono inter_subset_right))
  · intro i j hne
    exact Set.disjoint_left.mpr fun ω hi hj => hne (hd i j ω hi.2 hi.1 hj.1)
  · intro i
    rw [← he,inter_right_comm,← he]
    exact h i

end Competition

end TetrominoDeposition.Cell
