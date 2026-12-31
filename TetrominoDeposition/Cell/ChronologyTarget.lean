/-
Le Chen. Chronological decisions in a finite box of candidate launches. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.EligibilityTarget
public import TetrominoDeposition.Graphical.Marked
public import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

/-- Exactly the launches at sites of Λ during (r,T], in increasing time. -/
def inBox (Λ : Finset ℤ) (r T : Time) (n : Counts) (z : Slot) : Prop :=
  z.1 ∈ Λ ∧ candidates n z.1 r ≤ z.2 ∧ z.2 < candidates n z.1 T

def chronology (Λ : Finset ℤ) (r T : Time) (n : Counts) (J : List Slot) : Prop :=
  (∀ z, z ∈ J ↔ inBox Λ r T n z) ∧
    J.Pairwise (fun i j => stamp (candidates n) T i < stamp (candidates n) T j)

/-- Erase the scheduled bits and write the chosen outputs from the start. -/
def exteriorMask (J : List Slot) (K : Bits) : Bits :=
  fun z => if z ∈ J then false else K z

def writeMask : List Slot → Bits → List Bool → Bits
  | z::zs, K, b::bs => writeMask zs (update K z b) bs
  | _, K, _ => K

def slotEligible (u : ℝ) (r T : Time) (p : ParentHistory) (K : Bits) (z : Slot) :=
  testCandidate u r (stamp (candidates p.1.1) T z) p K z.1

def slotRule (u : ℝ) (r T : Time) (p : ParentHistory) (J : List Slot)
    (K : Bits) (z : Slot) : Rule := fun past =>
  slotEligible u r T p (writeMask J K past.reverse) z

def decision (δ : unitInterval) (u : ℝ) (r T : Time) (p : ParentHistory)
    (J : List Slot) (x : TrialField) :=
  let K := exteriorMask J (keepMask x)
  run δ true (J.map (slotRule u r T p J K)) initial (J.map x)

def changedMask (δ : unitInterval) (u : ℝ) (r T : Time) (p : ParentHistory)
    (J : List Slot) (x : TrialField) : Bits :=
  writeMask J (exteriorMask J (keepMask x)) (decision δ u r T p J x).past.reverse

def eligibleCount (u : ℝ) (r T : Time) (p : ParentHistory) (J : List Slot) (K : Bits) :=
  (J.filter (slotEligible u r T p K)).length

def boxStop (δ : unitInterval) (u : ℝ) (r T : Time) (p : ParentHistory)
    (J : List Slot) (x : TrialField) : ℝ :=
  if 2 ≤ (decision δ u r T p J x).density then 1 else 0

def readBox (Λ : Finset ℤ) (r T : Time) (n : Counts) : List Slot :=
  Graphical.pick (chronology Λ r T n) id []

def ChronologicalTrials : Prop :=
  ∀ (Λ : Finset ℤ) (r T : Time),
    (∀ J, MeasurableSet {n | readBox Λ r T n = J}) ∧
    (∀ n, good n → ∀ J, chronology Λ r T n J ↔ readBox Λ r T n = J) ∧
    ∀ (p : ParentHistory), good p.1.1 → ∀ J, chronology Λ r T p.1.1 J →
    J.Nodup ∧
    (∀ z ∈ J, let t := stamp (candidates p.1.1) T z
      t ∈ Ioc r T ∧ ring (candidates p.1.1) z.1 t ∧ slotAt (candidates p.1.1) z.1 t = z) ∧
    ∀ (δ : unitInterval) (u : ℝ),
      let M := changedMask δ u r T p J
      (∀ x z, (z ∉ J → M x z = keepMask x z) ∧
        (keepMask x z = true → M x z = true) ∧
        (boxStop δ u r T p J x = 0 → z ∈ J → extraMask x z = true →
          slotEligible u r T p (M x) z = true → M x z = true)) ∧
      ∀ G : Bits → ℝ, (∀ K, 0 ≤ G K) →
        Represents δ J (G ∘ keepMask) (G ∘ M)
          (fun x => (eligibleCount u r T p J (keepMask x) : ℝ))
          (boxStop δ u r T p J)

end TetrominoDeposition.Cell
