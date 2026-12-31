/-
Le Chen. Finite backward words and the graphical searches on the line. Book, Chapters 13 and
14. As credited in Chapter 13, the competing-source comparison was suggested by the Hexagon preprint
on planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WordDualityTarget
public import TetrominoDeposition.Cell.CandidateMasks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z : Board} {h : Profile ℝ} {i j y : ℤ} {v a : ℝ} {e : Bool}
  {n : Counts} {B : Bits} {Λ : Finset ℤ} {s t u : Time}
  {z : Key} {J : List Key} {w : Set Time}

def columnMask (Λ : Finset ℤ) : Bits := fun q => decide (q.1 ∈ Λ)

lemma active_columns (n : Counts) (Λ : Finset ℤ) :
    columns n Λ = stream true n (columnMask Λ) := by
  funext i t
  by_cases hi : i ∈ Λ <;> simp [columns,stream,splitAt,splitCount,hits,columnMask,hi]

lemma columns_good (hn : good n) (Λ : Finset ℤ) : good (columns n Λ) := by
  rw [active_columns]
  refine ⟨((decomposition _ hn.1 _).2 true).1,?_⟩
  intro s t hst i
  obtain ⟨k,hk⟩ := hn.2 s t hst i
  exact ⟨k,fun hc => hk (subchain_stream hn.1 true hc)⟩

lemma columns_ring (hn : regular n) :
    ring (columns n Λ) i u ↔ ring n i u ∧ i ∈ Λ := by
  rw [active_columns,stream_ring hn]
  simp [columnMask]

lemma fires_columns (n : Counts) (hi : i ∈ Λ) (u : Time) (b : Marks) (g : Mark) :
    fires n b i u g ↔ fires (columns n Λ) b i u g := by
  simp [fires,ring,columns,hi]

end Competition

end TetrominoDeposition.Cell
