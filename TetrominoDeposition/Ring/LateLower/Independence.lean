/-
Le Chen. Independence on the two outside intervals and on disjoint blocks. Book L:rc-late,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateLower.Window
public import TetrominoDeposition.Ring.FreshIntervals.Closure
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Late

open Graphical Lift Returns
attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]

/-- Four deterministic cuts may repeat. The first and last slices are
jointly independent of the middle, and independent of each other. -/
lemma three_words (L : ℕ) [NeZero L] (hm : MarkedClocks α P N M)
    {t a b u : Time} (hta : t ≤ a) (hab : a ≤ b) (hbu : b ≤ u) :
    let W := window L N M
    IndepFun (fun ω => (W t a ω, W b u ω)) (W a b) P ∧ IndepFun (W t a) (W b u) P := by
  let τ : Fin 4 → Time := ![t,a,b,u]
  have hτ : Monotone τ := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact hta
    · exact hab
    · exact hbu
  have hi := Intervals.joint (k := 3) L hm hτ
  exact ⟨hi.indepFun_prodMk (fun _ => slice_meas L hm _ _) 0 2 1 (by decide) (by decide),
    hi.indepFun (show (0 : Fin 3) ≠ 2 by decide)⟩

end TetrominoDeposition.Ring.Late
