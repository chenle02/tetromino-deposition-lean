/-
Le Chen. Finite backward words and the graphical searches on the line. Book, Chapters 13 and
14. As credited in Chapter 13, the competing-source comparison was suggested by the Hexagon preprint
on planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.OfferDual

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

lemma evaluate_spread (i : ℤ) (e : Bool) (g : evaluates Z (readRow (i,e) h) v) :
    evaluates (spread Z i e) h v := by
  change IsGreatest (range (paid Z (readRow (i,e) h))) (v:Value) at g
  change IsGreatest (range (paid (spread Z i e) h)) (v:Value)
  have hu (j : ℤ) : paid (spread Z i e) h j ≤ (v:Value) := by
    obtain ⟨k,hk⟩ := to_row Z h i e j
    exact hk.trans (g.2 (mem_range_self k))
  obtain ⟨j,hj⟩ := g.1
  obtain ⟨k,hk⟩ := from_row Z h i e j
  exact ⟨⟨k,le_antisymm (hu k) (hj.symm.trans_le hk)⟩,by rintro _ ⟨l,rfl⟩; exact hu l⟩

lemma evaluate_fold (l : List Letter) (Z : Board) (h : Profile ℝ)
    (g : evaluates Z (l.foldr readRow h) v) :
    evaluates (l.foldl (fun Y z => spread Y z.1 z.2) Z) h v := by
  induction l generalizing Z with
  | nil => exact g
  | cons z l ih =>
    rcases z with ⟨i,e⟩
    exact ih _ (evaluate_spread i e g)

lemma evaluate_source (y : ℤ) (a : ℝ) (h : Profile ℝ) :
    evaluates (source y a) h (a+h y) := by
  constructor
  · exact ⟨y,by simp [source,WithBot.coe_add]⟩
  rintro _ ⟨j,rfl⟩
  by_cases he : j = y
  · subst j
    simp [source,WithBot.coe_add]
  · simp [source,he]

lemma evaluate_search (l : List Letter) (y : ℤ) (a : ℝ) (h : Profile ℝ) :
    evaluates (search y a l) h (a + l.foldr readRow h y) :=
  evaluate_fold _ _ _ (evaluate_source _ _ _)

end Competition

end TetrominoDeposition.Cell
