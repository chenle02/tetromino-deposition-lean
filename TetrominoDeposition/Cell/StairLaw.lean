/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.StairFactor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

omit [MeasurableSpace Ω] in
lemma order_successor (N : Ω → Counts) (B : Ω → Bits) (s t : Time)
    (k : ℕ) (f : ℕ → ℤ) :
    orderEvent N B s (k+1) f t = ⋃ q : TrialCut s t,
      orderEvent N B s k (f ∘ Nat.succ) (trialTime q) ∩ stickyLater N B (f 0) (trialTime q) t := by
  ext ω
  simp only [orderEvent,stair,stickyLater,mem_iUnion,mem_inter_iff,mem_ofPred_eq]

/-- Replacing the prescribed sites by a single repeated site
preserves every tail of the number of successive arrivals. -/
lemma stair_mass (h : MarkedClocks α P N B) (s t : Time) (k : ℕ)
    (f g : ℕ → ℤ) : P (orderEvent N B s k f t) = P (orderEvent N B s k g t) := by
  induction k generalizing f g t with
  | zero => simp [orderEvent,stair]
  | succ k ih =>
    rw [order_successor,order_successor]
    refine cut_union_eq (stair_order h s t k (f ∘ Nat.succ) (f 0))
      (stair_order h s t k (g ∘ Nat.succ) (g 0))
      (fun _ => (orderEvent_meas h _ _ _ _).inter (stickyLater_meas h _ _ _))
      (fun _ => (orderEvent_meas h _ _ _ _).inter (stickyLater_meas h _ _ _)) ?_
    intro i j hij
    have he := trialTime_mono (show i.val ≤ j.val from hij)
    rw [stair_factor h _ _ _ _ he j.property.2.le,
      stair_factor h _ _ _ _ he j.property.2.le,ih _ (f ∘ Nat.succ) (g ∘ Nat.succ)]

end TetrominoDeposition.Cell
