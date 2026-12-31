/-
Le Chen. Independent ring words on a deterministic time partition. Book L:rc-late and
P:rc-poisson, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Concatenate
public import TetrominoDeposition.Ring.Lift.RingLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- Exchange the same coordinate of two vectors, keeping both results. -/
def Intervals.swapAt {k : ℕ} {E : Type*} (i : Fin k)
    (p : (Fin k → E) × (Fin k → E)) : (Fin k → E) × (Fin k → E) :=
  (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i))

/-- Joint law of all chronological words between consecutive cuts.
Each block includes its upper cut. Repeated cuts give empty words.
Resampling one block by exchange with an independent copy preserves
the joint product law of the two resulting vectors. -/
def FreshIntervals.{u} : Prop :=
  ∀ α : unitInterval, InputsExist.{u} α ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
    ∀ (L : ℕ) [NeZero L] (k : ℕ) (t : Fin (k+1) → Time), Monotone t →
      let W := fun (ω : Ω) (i : Fin k) =>
        Returns.sliceWord L (N ω) (M ω) (t i.castSucc) (t i.succ)
      let Z := fun (i : Fin k) (ω : Ω) =>
        Lift.word L (N ω) (M ω) (t i.succ - t i.castSucc)
      let Q := Measure.pi fun i => P.map (Z i)
      (∀ i, IdentDistrib (fun ω => W ω i) (Z i) P P) ∧
      iIndepFun (fun i ω => W ω i) P ∧ MeasurePreserving W P Q ∧
      (∀ᵐ ω ∂P, (List.ofFn (W ω)).flatten =
        Returns.sliceWord L (N ω) (M ω) (t 0) (t (Fin.last k))) ∧
      ∀ i : Fin k, MeasurePreserving (Intervals.swapAt i) (Q.prod Q) (Q.prod Q)

end TetrominoDeposition.Ring
