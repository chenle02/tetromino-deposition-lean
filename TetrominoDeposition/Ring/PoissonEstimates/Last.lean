/-
Le Chen. A fresh last interval for the separation of two columns. Book P:rc-poisson, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.Apart.ExitReader
public import TetrominoDeposition.Ring.FreshIntervals.Closure
public import TetrominoDeposition.Ring.Dynamics
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ring.PoissonEstimates

open Graphical Lift Returns
attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits}

/-- The incoming profile depends only on the prefix. The word on the
last interval has the fresh law, including when either interval is empty. -/
lemma last_interval (hm : MarkedClocks α P N M) (L : ℕ) [NeZero L]
    (t r : Time) (hr : r ≤ t) :
    let h := fun ω => run (sliceWord L (N ω) (M ω) 0 (t-r)) 0
    let suffix := fun ω => sliceWord L (N ω) (M ω) (t-r) t
    IdentDistrib suffix (fun ω => word L (N ω) (M ω) r) P P ∧
      AEMeasurable h P ∧ IndepFun h suffix P ∧
      ∀ᵐ ω ∂P, run (suffix ω) (h ω) = run (word L (N ω) (M ω) t) 0 := by
  intro h suffix
  let τ : Fin 3 → Time := ![0,t-r,t]
  have hs : 0 ≤ t-r := bot_le
  have ht : t-r ≤ t := tsub_le_self
  have hτ : Monotone τ := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact hs
    · exact ht
  obtain ⟨law, hi, _⟩ := (freshIntervals α).2 Ω P N M hm L 2 τ hτ
  have hw : IdentDistrib suffix (fun ω => word L (N ω) (M ω) (t-(t-r))) P P := law 1
  rw [tsub_tsub_cancel_of_le hr] at hw
  have mf : Measurable (fun w : List (Letter L) => run w 0) := measurable_of_countable _
  refine ⟨hw, mf.comp_aemeasurable (law 0).aemeasurable_fst, ?_, ?_⟩
  · exact (hi.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp mf measurable_id
  · filter_upwards [regular_ae hm.1] with ω hn
    have ha := slice_append L hn (M ω) hs ht
    rw [Separation.from_zero L hn] at ha
    rw [ha, run_append]

end TetrominoDeposition.Ring.PoissonEstimates
