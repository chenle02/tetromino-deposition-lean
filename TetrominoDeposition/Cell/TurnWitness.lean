/-
Le Chen. A gain at an integer tie, with a price interval for tilts. Book, Chapters 13 and 14.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.TieGainTarget
public import TetrominoDeposition.Cell.CommonTurnClosure
public import TetrominoDeposition.Cell.InsideBoxes

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {w : List Launch} {T : Time} {r m q : ℕ}
  {u b δ c M : ℝ} {i j y : ℤ} {e : Bool} {A D : List Letter}

lemma search_persists (A D : List Letter) (i : ℤ) :
    search 0 0 A i ≤ search 0 0 (A ++ D) i := by
  induction D using List.reverseRecOn with
  | nil => simp
  | append_singleton D z ih =>
    rw [← List.append_assoc]
    exact ih.trans (by
      unfold search
      rw [List.foldl_append (l':=[z])]
      exact spread_floor _ _ _ _)

lemma turn_witness (hy : 1 ≤ y) (g : turns y u A (i,e) D) (b : ℝ) :
    let H := (A ++ (i,e)::D).foldr readRow (fun j => u*(j:ℝ))
    H 0 ≤ H y - u*y + b → H y - u*y + b < H 0 + 1 →
    ∃ j : ℤ, (j = i+1 ∨ j = i-1) ∧ search 0 0 (A ++ (i,e)::D) j ≠ ⊥ := by
  intro H hlo hhi
  have hg : turns y u (keepOrdinary (liftWord A)) (i,e) (keepOrdinary (liftWord D)) := by
    simpa only [lift_keep] using g
  have ht := physical_contact hy hg b
  dsimp only at ht
  rw [lift_keep,lift_keep] at ht
  let p := (liftWord A).foldl send (runPair y u b)
  let j := 2*p.cut+1-i
  obtain ⟨_,hk,hj,_⟩ := ht hlo hhi
  have hy' : i = p.cut ∨ i = p.cut+1 := hk
  refine ⟨j,by unfold j; omega,?_⟩
  have hne : (send p (some i,e)).original.left j ≠ ⊥ := by
    intro he
    have hs : (send p (some i,e)).original.left j + (suffixHeight u (liftWord D) j : Value) =
        (H 0 : Value) := hj.1
    simp [he] at hs
  have hp : (send p (some i,e)).original =
      applyPair (start y (b-u*y)) (A ++ [(i,e)]) := by
    have he := line_projection (liftWord (A ++ [(i,e)])) (runPair y u b)
    rw [lift_keep] at he
    rw [liftWord,List.map_append,List.foldl_append] at he
    exact he
  rw [hp,pair_entries] at hne
  intro hbot
  have he := search_persists (A ++ [(i,e)]) D j
  rw [List.append_assoc,List.singleton_append,hbot] at he
  exact hne (le_bot_iff.mp he)

end Competition

end TetrominoDeposition.Cell
