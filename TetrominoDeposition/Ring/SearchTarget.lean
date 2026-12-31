/-
Le Chen. Finite searches and composition on a ring. Book, Chapters 4 and 6.
-/
module

public import TetrominoDeposition.Ring.ModelTarget
public import TetrominoDeposition.Cell.DepthTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ}

/-- Scan the supplied list in order. Skip any entries. A used anchor a
takes a+b to a+c. Neither offset depends on the mark. -/
inductive Chain (J C : Finset ℤ) :
    List (ZMod L) → ZMod L → ZMod L → ℕ → Prop where
  | nil (x) : Chain J C [] x x 0
  | skip {w x y k} (a) : Chain J C w x y k → Chain J C (a :: w) x y k
  | take {w} {a y : ZMod L} {k} {b c : ℤ} : b ∈ J → c ∈ C → Chain J C w (a + c) y k →
      Chain J C (a :: w) (a + b) y (k+1)

/-- For incoming search, scan latest first. For outgoing search,
scan earliest first with the two sets of offsets interchanged. -/
def reach (s : Cell.EndFixed) (w : List (ZMod L)) (x y : ZMod L) (k : ℕ) : Prop :=
  match s with
  | .output => Chain Cell.outputs Cell.inputs w.reverse x y k
  | .input => Chain Cell.inputs Cell.outputs w x y k

def seek (s : Cell.EndFixed) (w : List (ZMod L)) (x : ZMod L) (k : ℕ) : Prop :=
  ∃ y, reach s w x y k

def depth (s : Cell.EndFixed) (w : List (ZMod L)) (x : ZMod L) :=
  Cell.extent (seek s w x)

def slice {E : Type} (z : ℕ → E) (j m : ℕ) := (List.range m).map (fun i => z (j+i))

variable [NeZero L]

/-- Physical input x, physical output y. Maximize over all windings. -/
def weightsAt (w : List (Letter L)) (x y : ZMod L) : Set ℤ :=
  {q | ∃ v z, Walk w.reverse y.val v z q ∧ (z : ZMod L) = x}

def passage (w : List (Letter L)) (x y : ZMod L) : WithBot ℤ := by
  classical
  exact if (weightsAt w x y).Nonempty then ↑(sSup (weightsAt w x y)) else ⊥

def Composition (L : ℕ) [NeZero L] : Prop :=
  ∀ (w : List (Letter L)) (y : ZMod L),
    (0 : WithBot ℤ) ≤ passage w y y ∧
    (Fits w → IsGreatest {q : ℝ | ∃ x, ∃ r : ℤ, passage w x y = ↑r ∧ q = r}
      (run w 0 y)) ∧
    ∀ x, (passage w x y = ⊥ ↔ weightsAt w x y = ∅) ∧
      (∀ q : ℤ, passage w x y = ↑q ↔ IsGreatest (weightsAt w x y) q) ∧
      (passage [] x y = if x = y then 0 else ⊥) ∧
      ∀ u, IsGreatest (range fun z => passage w x z + passage u z y) (passage (w ++ u) x y)

/-- The step and endpoint bounds use integer lifts. Reducing a witness
modulo L also bounds the shortest ring distance. -/
def SearchBounds (L : ℕ) : Prop :=
  (∀ b ∈ Cell.outputs, ∀ c ∈ Cell.inputs, |c-b| ≤ 4) ∧
  (∀ (w : List (ZMod L)) s x,
    depth s w x ≤ w.length ∧ ∀ k, seek s w x k ↔ k ≤ depth s w x) ∧
  ∀ w : List (Letter L),
    let A := w.map Prod.fst
    (∀ y v x q, Walk w.reverse y v x q → ∃ k,
      reach .output A y x k ∧ reach .input A x y k ∧
      |x-y| ≤ 4 * (k : ℤ) ∧ |q| ≤ 4 * (k : ℤ)) ∧
    (Fits w → ∀ z, run w 0 z ≤ 4 * (depth .output A z : ℝ) ∧
      ∀ (J : Set (ZMod L)) (h g : Surface L), EqOn h g Jᶜ → run w h z ≠ run w g z →
        ∃ k, ∃ x ∈ J, reach .output A z x k)

variable {Ω : Type*} [MeasurableSpace Ω]

def CountDepth (P : Measure Ω) (X : Ω → ℕ → ZMod L) : Prop :=
  ∀ (s : Cell.EndFixed) (j m : ℕ) (x : ZMod L),
    let D := fun ω => depth s (slice (X ω) j m) x
    Measurable D ∧
    (∀ k : ℕ, P.real {ω | k ≤ D ω} ≤ (m.choose k : ℝ) * (24 / (L : ℝ))^k) ∧
    Integrable (fun ω => Real.exp (D ω)) P ∧
    (∫ ω, Real.exp (D ω) ∂P) ≤ Real.exp (24 * Real.exp 1 * m / L)

/-- j counts launches through the left endpoint and m counts the launches
in the interval. Only the pair's independence of the stream is required. -/
def TimeDepth (P : Measure Ω) (X : Ω → ℕ → ZMod L) : Prop :=
  ∀ (j m : Ω → ℕ), Measurable j → Measurable m →
    IndepFun (fun ω => (j ω,m ω)) X P → ∀ t : Time, HasLaw m (poissonMeasure (L*t)) P →
    ∀ s x, Cell.DepthLaw P (fun ω => seek s (slice (X ω) (j ω) (m ω)) x) (24 * (t : ℝ))

/-- Observe exactly the letters after the left count through the right
count in the reader of ModelAndClocks. Here t is the right endpoint. -/
def IntervalDepth (P : Measure Ω) (N : Ω → Counts) (A : SiteCounts L → ℕ → ZMod L) : Prop :=
  let C := sites L ∘ N
  let K := total ∘ C
  ∀ s t : Time, s ≤ t → ∀ side x, Cell.DepthLaw P
    (fun ω => seek side (slice (A (C ω)) (K ω s) (K ω t - K ω s)) x)
    (24 * ((t : ℝ) - s))

def RingSearch.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L], Composition L ∧ SearchBounds L ∧
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P],
      (∀ X : S → ℕ → ZMod L, IID P (uniformOn univ) X → CountDepth P X ∧ TimeDepth P X) ∧
      ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] N B (A : SiteCounts L → ℕ → ZMod L),
        ClockLaw μ P N B A → IntervalDepth P N A

end TetrominoDeposition.Ring
