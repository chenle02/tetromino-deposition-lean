/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.BeforeSticky

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

/-- The first actual move in a backwards path reads a sticky site.
Even if the chosen move initially points left, a path with earlier
endpoint to the right can use the right predecessor by exchange. -/
lemma first_sticky (hn : good n) {w : Set Time} {cs : List ℤ} {a : ℤ}
    (h : Route n (marks b) s y w cs x a) (hw : w ⊆ Ioc s t) (hy : y < x) :
    ∃ q : TrialCut s t, canReach n b s (trialTime q) x (y+1) ∧
      stream true n b y (trialTime q) < stream true n b y t := by
  induction h with
  | stop => exact (lt_irrefl _ hy).elim
  | @step y w u i g c cs x a hu hf hit last read tail ih =>
    obtain ⟨hi,hc⟩ := cell_neighbor hf hit read
    subst i
    have hh := hw hu
    rcases hc with h₀|⟨he,hc⟩
    · subst c
      rw [add_zero] at ih
      exact ih (fun v hv => ⟨hv.1,hv.2.le.trans hh.2⟩) hy
    obtain ⟨q,hq⟩ := earlier_cut hh.1 tail
    have ht := q.property
    refine ⟨⟨q,ht.1,ht.2.trans_le hh.2⟩,?_,?_⟩
    · rcases lt_or_eq_of_le (show y+c ≤ y+1 by omega) with hd|hd
      · exact (reach_cross hn ht.1.le hq hd (by omega)).2
      · rwa [hd] at hq
    · obtain ⟨hs,hr⟩ := (decomposition _ hn.1 b).2 true
      have hring := (hr y u).mpr ⟨hf.1,he⟩
      have hm := (hs y).2.1
      exact ((hm.le_leftLim ht.2).trans_lt hring.2).trans_le (hm hh.2)

end TetrominoDeposition.Cell
