/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidTie

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {F : ℤ → Set Time} {n : Counts} {b : Bits} {T s t r : Time}
  {y c : ℤ} {top : Bool} {l : List ℤ} {u : ℝ} {X Y : Counts × Bits}

def avoidPick {α : Type} (T : Time) (u : ℝ) (F : ℤ → Set Time)
    (f : List ℤ → α) (a : α) (x : Counts × Bits) :=
  Graphical.pick (avoidWinner u (avoidFamily T F x)) f a

lemma avoid_pick_eq {α : Type} {f : List ℤ → α} {a : α}
    (h : avoidWinner u (avoidFamily T F X) l) :
    avoidPick T u F f a X = f l :=
  pick_eq _ _ (avoid_unique h)

lemma avoid_pick_meas {α : Type} (T : Time) (u : ℝ) (hf : ∀ z, OrdConnected (F z))
    (f : List ℤ → α) (a p : α) :
    MeasurableSet {x | avoidPick T u F f a x = p} := by
  let : MeasurableSpace α := ⊤
  have hw (l : List ℤ) :
      MeasurableSet {x | avoidWinner u (avoidFamily T F x) l} :=
    (avoid_family_meas T hf l).inter (test_forall fun k =>
      test_imp (avoid_family_meas T hf k) (test_const (wordPay u k ≤ wordPay u l ∧
        (wordPay u k = wordPay u l → Encodable.encode l ≤ Encodable.encode k))))
  have hm : Measurable (avoidPick T u F f a) :=
    measurable_pick (f:=fun _ => f) (a:=fun _ => a) hw
      (fun _ => measurable_const) measurable_const
  exact hm (t:={p}) trivial

def avoidBest (T : Time) (u : ℝ) (F : ℤ → Set Time) :=
  avoidPick T u F some none

def avoidPath (T : Time) (u : ℝ) :=
  avoidPick T u (fun _ => ∅) id []

end Chord

end TetrominoDeposition.Cell
