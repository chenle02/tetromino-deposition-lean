/-
Le Chen. Finite backward words and the graphical searches on the line. Book, Chapters 13 and
14. As credited in Chapter 13, the competing-source comparison was suggested by the Hexagon preprint
on planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.ScheduleAnswer
public import TetrominoDeposition.Cell.OfferIterate
public import TetrominoDeposition.Graphical.Space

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

lemma eventually_flow (hn : good n) (hst : s ≤ t) (y : ℤ) :
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ (B : Bits) (h : Profile ℝ),
      flow realStep n (marks B) s h t y =
        flow realStep (columns n Λ) (marks B) s h t y := by
  obtain ⟨k,hk⟩ := hn.2 s t hst y
  let S := Finset.Icc (y-4*((k:ℤ)+1)) (y+4*((k:ℤ)+1))
  filter_upwards [eventually_ge_atTop S] with Λ hΛ B h
  refine local_flow reads_real hn (marks B) s t hst y (k+1) hk _ _ _ _
    (columns_good hn Λ) (fun _ _ => rfl) ?_ t ⟨hst,le_rfl⟩
  intro i hi u _ g
  rw [abs_le] at hi
  have hmem : i ∈ S := Finset.mem_Icc.mpr (by omega)
  exact fires_columns n (hΛ hmem) _ _ _

lemma eventual_search (hn : good n) (hst : s ≤ t) (y : ℤ) :
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ J, schedule n Λ s t J →
      ∀ (B : Bits) (h : Profile ℝ) (a : ℝ),
        evaluates (search y a (letters B J)) h (a + flow realStep n (marks B) s h t y) := by
  filter_upwards [eventually_flow hn hst y] with Λ he J hg B h a
  rw [he B h,← hg.flow_eq hn]
  exact evaluate_search _ _ _ _

end Competition

end TetrominoDeposition.Cell
