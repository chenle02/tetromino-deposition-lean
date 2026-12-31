/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.SliceUnion
public import TetrominoDeposition.Cell.MarginSlice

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

def priceSlice (d : ℤ) (L : ℕ) [NeZero L] (y : ℤ) (u b δ : ℝ) (m : ℕ) (T : Time)
    (N : Ω → Counts) (B : Ω → Bits) (i : Fin ⌈(T:ℝ)⌉₊) : Set Ω :=
  {ω | margin y u b δ (supplied d L (N ω) (B ω) T) ∧ inSlice d L y u m T (N ω) (B ω) i}

lemma price_slice (g : MarkedClocks α P N B) (hT : 2 ≤ T) (d : ℤ) (L : ℕ) [NeZero L]
    (hy : 1 ≤ y) (u b δ : ℝ) (m : ℕ) (i : Fin ⌈(T:ℝ)⌉₊) :
    let F := priceSlice d L y u b δ m T N B i
    let G := {ω | netGain y u b δ (supplied d L (N ω) (B ω) T)}
    pairFactor α (sliceWidth T) m * P.real F ≤ P.real (F ∩ G) := by
  intro F G
  let s := sliceEnd T i
  let t := sliceEnd T (i.val+1)
  let R := fun a b ω => sliceWord d L (N ω) (B ω) a b
  let X := fun ω => R t T ω ++ R s t ω ++ R 0 s ω
  have he : ∀ᵐ ω ∂P, supplied d L (N ω) (B ω) T = X ω := by
    obtain ⟨hs,ht,_⟩ := slice_bounds hT i.isLt
    exact (regular_ae g.1).mono fun ω hω => slice_append hω _ _ _ hs ht
  let E := {ω | margin y u b δ (X ω) ∧ inSlice d L y u m T (N ω) (B ω) i}
  let H := {ω | netGain y u b δ (X ω)}
  have e : F =ᵐ[P] E := by
    filter_upwards [he] with ω hω
    simp only [F,priceSlice,E,Set.mem_ofPred_eq,hω]
  have f : G =ᵐ[P] H := by
    filter_upwards [he] with ω hω
    simp only [G,H,Set.mem_ofPred_eq,hω]
  obtain ⟨hs,ht,h⟩ := slice_bounds hT i.isLt
  rw [measureReal_congr e,measureReal_congr (e.inter f),← h]
  exact margin_gain g hs ht d L hy u b δ m

end Competition

end TetrominoDeposition.Cell
