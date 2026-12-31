/-
Le Chen. Deterministic exchanges of the clocks around a cut. Book, Chapter 16. The book
follows Section 28 of the all-sticky draft (6cb3e62, directed by James Stephens) and the
planar exchange of the FPP-fluctuations project (Theorem 22.1, Sections 24–31).
-/
module

public import TetrominoDeposition.Cell.AxisTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Integer storage makes subtraction exact even off the support of
the clock law. The fields sampled from that law still count launches. -/
abbrev RecordZ := Tag → Time → ℤ
abbrev AxisZ := RecordZ × RecordZ
abbrev Copies := AxisZ × AxisZ
abbrev Horizon := Tag → Time

def storeField (x : ClockField) : RecordZ := fun p t => x p t

/-- Replace the interval from zero through b at each tag. Keep all
later increments of x. Both halves use elapsed time away from the cut. -/
def splice (b : Horizon) (x y : RecordZ) : RecordZ :=
  fun p t => y p (min t (b p)) + (x p t - x p (min t (b p)))

def refill (b : Horizon) (x y : AxisZ) : AxisZ :=
  (splice b x.1 y.1, splice b x.2 y.2)

def exchangeAt (b : Horizon) (z : Copies) : Copies :=
  (refill b z.1 z.2, refill b z.2 z.1)

def fillAt (b : Horizon) (z v : Copies) : Copies :=
  (refill b z.1 v.1, refill b z.2 v.2)

def assignment (L : List Horizon) (z : Copies) : Copies :=
  L.foldl (fun w b => exchangeAt b w) z

/-- The deterministic laws needed before inspecting any shell tests.
The flip of the fresh filling is the transposition of its two copies. -/
def DeterministicExchanges.{u} : Prop :=
  (∀ b, Involutive (exchangeAt b) ∧
    (∀ z v w, fillAt b (fillAt b z v) w = fillAt b z w) ∧
    (∀ z (v : Copies), fillAt b (exchangeAt b z) v.swap = exchangeAt b (fillAt b z v)) ∧
    ∀ c, Function.Commute (exchangeAt b) (exchangeAt c) ∧
      (c ≤ b → ∀ z v, fillAt b (exchangeAt c z) v = fillAt b z v)) ∧
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
    let Q := P.map (fun ω => storeField (fieldOf (N ω) (B ω)))
    let R := Q.prod Q
    let M := R.prod R
    MeasurePreserving Prod.swap M M ∧
    (∀ b, MeasurePreserving (exchangeAt b) M M ∧
      MeasurePreserving (uncurry (fillAt b)) (M.prod M) M) ∧
    ∀ L, MeasurePreserving (assignment L) M M

end TetrominoDeposition.Cell
