/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.WinnerTest
public import TetrominoDeposition.Cell.GrowBoxes
public import TetrominoDeposition.Cell.CommonTurnClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {n : Counts} {α : unitInterval}
  {y i j : ℤ} {u : ℝ} {s t r : Time} {B R : Bits} {W : List Letter}
  {h : Profile ℝ} {Z : Board}

def completeRead (n : Counts) (t : Time) (i : ℤ) (B : Bits) (W : List Letter) :=
  ∀ f : Profile ℝ,
    evaluates (search i 0 W) f (flow realStep n (marks B) 0 f t i)

lemma completeRead.final (hW : completeRead n t i B W) (f : Profile ℝ) :
    W.foldr readRow f i = flow realStep n (marks B) 0 f t i := by
  have hg := wordDuality.1 W i 0 f
  rw [zero_add] at hg
  exact WithBot.coe_inj.mp (hg.unique (hW f))

lemma completeRead.winner (hW : completeRead n t i B W) (hn : good n) (u : ℝ) (j : ℤ) :
    search i 0 W j + (initialLine u j : Value) =
      (W.foldr readRow (initialLine u) i : Value) ↔ winsFrom n B t i u j := by
  rw [hW.final,bonus_route hn]
  exact bonus_board (hW _) (hW _)

lemma read_all_profiles (hn : good n) (t : Time) (i : ℤ) :
    ∀ᶠ q : ℕ in atTop, ∀ B : Bits, completeRead n t i B
      (keepOrdinary (supplied (-q : ℤ) (2*q+2) n B t)) := by
  obtain ⟨Λ,hΛ⟩ := eventually_atTop.1 (eventual_search hn (s:=0) (t:=t) bot_le i)
  filter_upwards [contains_eventually Λ] with q hq B f
  obtain ⟨J,hJ,he⟩ := ((pairedWords.{0} (-q : ℤ) (2*q+2) t).1 n hn.1 B).2
  rw [← he]
  simpa only [zero_add] using hΛ _ hq J hJ B f 0

lemma both_reads (hn : good n) (h₀ : completeRead n t 0 B W)
    (hy : completeRead n t y B W) (u : ℝ) (j : ℤ) :
    let H := W.foldr readRow (initialLine u)
    sharedAt (applyPair (start y 0) W) (initialLine u) (H 0) (H y) j ↔
      winsFrom n B t 0 u j ∧ winsFrom n B t y u j := by
  intro H
  rw [pair_entries]
  exact and_congr (h₀.winner hn u j) (hy.winner hn u j)

end Competition

end TetrominoDeposition.Cell
