/-
Le Chen. Splitting a set of pairs with fixed background launches. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {M : ℕ} [NeZero M]

/-- The lower representative supplies the common clock. The two true
channels supply private clocks. Ignore unused proposals. -/
def emit (A : Set (ZMod M)) (z : Slot M) : List (Letter M) := by
  classical
  exact if z.1.1 ∈ A then
    if z.1.2 then [(z.1.1,z.2)]
    else if z.1.1.val < (twin z.1.1).val then [(z.1.1,z.2),(twin z.1.1,z.2)]
    else []
  else []

abbrev Background (M : ℕ) := Time × Letter M × Bool
abbrev Program (M : ℕ) := List (Option (List (Letter M)))

def fixedGroup (d : Background M) :=
  if d.2.2 then [d.2.1,duplicate d.2.1] else [d.2.1]

/-- A missing entry consumes the next random proposal. At each fixed time
use exactly the number of proposals given by the total count path K. -/
def program (K : Time → ℕ) (T : Time) (j : ℕ) : List (Background M) → Program M
  | [] => List.replicate (K T - j) none
  | d :: D => List.replicate (K d.1 - j) none ++
      some (fixedGroup d) :: program K T (K d.1) D

def fill (A : Set (ZMod M)) (p : Program M) (z : ℕ → Slot M) : List (Letter M) :=
  match p with
  | [] => []
  | some w :: ps => w ++ fill A ps z
  | none :: ps => emit A (z 0) ++ fill A ps (fun k => z (k+1))

def pairedWord (A : Set (ZMod M)) (T : Time) (D : List (Background M))
    (n : Counts) (b : Cell.Bits) (u : JarRows M) :=
  fill A (program (total (sites M n)) T 0 D) (choices n b u)

def permitted (L : ℕ) (μ : Measure Mark) (D : List (Background M)) (v : Option Visit) : Prop :=
  (5 ≤ L ∧ v = none) ∨
  (3 ≤ L ∧ (∀ a, μ {a} ≠ 0 → isCell a) ∧ (∀ d ∈ D, isCell d.2.1.2) ∧
    ∀ I c d, v = some (I,c,d) → 0 ≤ d)

def fixedOutside (A : Set (ZMod M)) (T : Time) (D : List (Background M)) : Prop :=
  (∀ i, twin i ∈ A ↔ i ∈ A) ∧ D.Pairwise (fun d e => d.1 < e.1) ∧
    ∀ d ∈ D, d.1 ≤ T ∧ d.2.1.1 ∉ A

/-- Nondecreasing success probability for any fixed outside launches.
The two experiments may live on different probability spaces. -/
def RingSplitting.{u} : Prop :=
  PairInsertion ∧ SplitClocks.{u} ∧
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] (T : Time)
    (A : Set (ZMod (2*L))) (D : List (Background (2*L))), fixedOutside A T D →
      ∀ v, permitted L μ D v → ∀ (f g : Surface (2*L)) (s : ℝ)
        (θ η : unitInterval), θ ≤ η →
      ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → Counts) (B : S → Cell.Bits) (U : S → JarRows (2*L)),
          SplitInputs θ μ P N B U →
      ∀ (S' : Type u) [MeasurableSpace S'] (Q : Measure S') [IsProbabilityMeasure Q]
        (N' : S' → Counts) (B' : S' → Cell.Bits) (U' : S' → JarRows (2*L)),
          SplitInputs η μ Q N' B' U' →
        let F := fun n b u => wins v f g s (pairedWord A T D n b u)
        MeasurableSet {ω | F (N ω) (B ω) (U ω)} ∧
        MeasurableSet {ω | F (N' ω) (B' ω) (U' ω)} ∧
        P {ω | F (N ω) (B ω) (U ω)} ≤ Q {ω | F (N' ω) (B' ω) (U' ω)}

end TetrominoDeposition.Ring
