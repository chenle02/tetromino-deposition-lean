/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.WindowEvent
public import TetrominoDeposition.Cell.WindowThreshold
public import TetrominoDeposition.Cell.ScoreMGF

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t a : Time} {v ε β d δ : ℝ} {T : ℕ} {m : ℕ} {x y : ℤ} {g : Mark}

def reserveTime (β : ℝ) (T : ℕ) : Time := T + (⌊β*T⌋₊ : ℕ)

def longEvent (N : Ω → Counts) (B : Ω → Marks) (side : EndFixed)
    (u v β : ℝ) (T : ℕ) : Set Ω :=
  {ω | v+β < scoreFromZero N B side u 0 (reserveTime β T) ω / (reserveTime β T : ℝ)}

def failedSites (N : Ω → Counts) (B : Ω → Marks) (side : EndFixed)
    (β δ : ℝ) (T : ℕ) :=
  ⋃ j ∈ Finset.range ⌊δ*T⌋₊, badMove N B side T ⌊β*T⌋₊ j

lemma window_union (h : Inputs μ P N B) (side : EndFixed)
    (hv : 0 ≤ v) (hβ : 0 < β) (hδ : 0 < δ)
    (he : (v+β)*(1+β) + |u| * δ < v+ε) (ht : 0 < T) :
    P.real (highWindow N B side u (v+ε) δ T) ≤
      P.real (longEvent N B side u v β T) + P.real (failedSites N B side β δ T) := by
  rw [shifted_mass h side u (v+ε) δ T ⌊β*T⌋₊]
  refine le_trans (real_event_le ?_) (measureReal_union_le _ _)
  filter_upwards [search_event h.1] with ω hω
  rintro ⟨j,hj,hp⟩
  by_cases hb : ω ∈ badMove N B side T ⌊β*T⌋₊ j
  · exact Or.inr (mem_biUnion (Finset.mem_range.mpr hj) hb)
  have h₀ : 0 ≤ passage (N ω) (B ω) (reserveStart side T) (reserveStart side T + ⌊β*T⌋₊)
      (side.start 0 j) (side.finish 0 j) := le_of_not_gt hb
  exact Or.inl (ratio_high hv hβ hδ he hj ht hp (origin_comparison hω.1 hω.2 j h₀ u))

end TetrominoDeposition.Cell
