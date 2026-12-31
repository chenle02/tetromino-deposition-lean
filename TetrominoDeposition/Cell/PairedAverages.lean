/-
Le Chen. The expected gain from increasing the separation by one. Book, Chapters 13 and 14.
As credited in Chapter 13, the idea of competing sources came from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WordAverages

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology

variable {n : Counts} {Y : Pair} {h : Profile ℝ} {p : Race}
  {i j y d : ℤ} {u a b r : ℝ} {t : Time} {B : Bits} {J : List Key}
  {Λ Γ : Finset ℤ} {w W : List Letter}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
def shiftedBox (y : ℤ) (u b : ℝ) (t : Time) (q : ℕ) (n : Counts) (B : Bits) :=
  moved (-q : ℤ) (2*q+2) (runPair y u b) (supplied (-q : ℤ) (2*q+2) n B t)

lemma base_avg (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (u b : ℝ) :
    let F := fun q ω => priced y u b (baseBox t q (N ω) (M ω))
    (∀ q, Integrable (F q) P) ∧
      Tendsto (fun q => ∫ ω, F q ω ∂P) atTop
        (𝓝 (∫ ω, fullPrice y u b t (N ω) (M ω) ∂P)) := by
  apply price_avg h t y u b (baseBox t) (fun q => baseBox_meas h t q _)
  · intro q n hn B
    exact ⟨_,_,((pairedWords.{0} (-q : ℤ) (2*q+2) t).1 n hn B).2⟩
  · intro n hn B
    exact (large_boxes y u b t hn B).mono fun _ g => g.2

lemma shifted_avg (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (u b : ℝ) :
    let F := fun q ω => priced (y+1) u b (shiftedBox y u b t q (N ω) (M ω))
    (∀ q, Integrable (F q) P) ∧
      Tendsto (fun q => ∫ ω, F q ω ∂P) atTop
        (𝓝 (∫ ω, fullPrice (y+1) u b t (N ω) (M ω) ∂P)) := by
  have hl (q : ℕ) := supplied_law h (-q : ℤ) (2*q+2) (runPair y u b) t (priced (y+1) u b)
  have hs := price_avg h t (y+1) u b (fullBox t) (fun q => (hl q).aemeasurable_snd)
    (fun q n hn B => ⟨_,_,((pairedWords.{0} (-q : ℤ) (2*q+2) t).1 n hn B).1⟩)
    (fun n hn B => (large_boxes (y+1) u b t hn B).mono fun _ g => g.1)
  exact ⟨fun q => (hl q).integrable_iff.mpr (hs.1 q),
    hs.2.congr' (Eventually.of_forall fun q => (hl q).integral_eq.symm)⟩

end Competition

end TetrominoDeposition.Cell
