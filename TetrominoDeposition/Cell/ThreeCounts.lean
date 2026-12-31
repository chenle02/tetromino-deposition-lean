/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.StreamAtom
public import TetrominoDeposition.Ring.CountLaw
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.SuccPred

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {K : Ω → Time → ℕ} {X : Ω → ℕ → Label L} {U V W : List (Label L)}

/-- The first two cuts and terminal time. -/
def countGrid (s t T : Time) (i : Fin 4) : Time :=
  if i = 0 then 0 else if i = 1 then s else if i = 2 then t else T

lemma countGrid_mono (hst : s ≤ t) (htT : t ≤ T) :
    Monotone (countGrid s t T) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  fin_cases i
  · exact bot_le
  · exact hst
  · exact htT

def countTriple (a b c : ℕ) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c

def incrementTriple (s t T : Time) (R : Time → ℕ) (i : Fin 3) :=
  R (countGrid s t T i.succ) - R (countGrid s t T i.castSucc)

lemma triple_eq (s t T : Time) (R : Time → ℕ) (a b c : ℕ) :
    incrementTriple s t T R = countTriple a b c ↔
    R s - R 0 = a ∧ R t - R s = b ∧ R T - R t = c := by
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
  · rintro ⟨h0,h1,h2⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

lemma three_counts (L : ℕ) [NeZero L] (h : Clocks P N)
    (hst : s ≤ t) (htT : t ≤ T) (a b c : ℕ) :
    P.real ((incrementTriple s t T ∘ combined L ∘ N) ⁻¹' {countTriple a b c}) =
      (poissonMeasure (L*s)).real {a} *
      (poissonMeasure (L*(t-s))).real {b} *
      (poissonMeasure (L*(T-t))).real {c} := by
  let g := countGrid s t T
  have hg := countGrid_mono hst htT
  let μ := fun i : Fin 3 => poissonMeasure (L * (g i.succ - g i.castSucc))
  have hi := Ring.total_steps L h 3 g hg
  have hl : HasLaw (incrementTriple s t T ∘ combined L ∘ N) (Measure.pi μ) P :=
    hi.hasLaw_pi (fun i => Ring.total_increment_law L h (hg i.castSucc_le_succ))
  rw [measureReal_def,← Measure.map_apply_of_aemeasurable hl.aemeasurable
    (measurableSet_singleton _),hl.map_eq,Measure.pi_singleton,Fin.prod_univ_three,
    ENNReal.toReal_mul,ENNReal.toReal_mul]
  change (poissonMeasure (L*(s-0))).real {a} *
    (poissonMeasure (L*(t-s))).real {b} * (poissonMeasure (L*(T-t))).real {c} = _
  rw [tsub_zero]

end Competition

end TetrominoDeposition.Cell
