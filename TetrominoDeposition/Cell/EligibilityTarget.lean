/-
Le Chen. Eligibility of a proposed launch from the retained past. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.ProposalTarget
public import TetrominoDeposition.Graphical.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

def slotAt (n : Counts) (i : ℤ) (t : Time) := (i,leftLim (n i) t)

def earlierMask (n : Counts) (t : Time) (K L : Bits) : Prop :=
  ∀ i v, v < t → ring (candidates n) i v →
    K (slotAt (candidates n) i v) = L (slotAt (candidates n) i v)

/-- Ancestor of site i immediately before t. Exclude launches at t. -/
def openOrigin (u : ℝ) (r t : Time) (p : ParentHistory) (i : ℤ) : ℤ :=
  let C := bestParents p.1.1 p.1.2 0 t (initialLine u) true p.2
  (selected p.1.1 C (Ioo r t) i).2.1

def proposedOffset (u : ℝ) (t : Time) (p : ParentHistory) (i : ℤ) (E R : Bool) : ℤ :=
  bestMove E true R (fun c => leftLim
    (fun v => flow realStep p.1.1 (marks p.1.2) 0 (initialLine u) v (i+c)) t)

/-- Would the new height inherit the mark if this candidate rang? -/
def eligible (u : ℝ) (r t : Time) (p : ParentHistory) (i : ℤ) (E R : Bool) : Bool :=
  decide (openOrigin u r t p (i + proposedOffset u t p i E R) = 0)

def testCandidate (u : ℝ) (r t : Time) (p : ParentHistory) (K : Bits) (i : ℤ) :=
  let z := slotAt (candidates p.1.1) i t
  eligible u r t (maskedHistory p K true) i (p.1.2 z) (p.2 z)

/-- Joint readers through any bounded horizon, including at random times. -/
def EligibilityReaders : Prop :=
  ∀ (u : ℝ) (r T : Time),
    ∃ (W : (ParentHistory × Time) × ℤ → ℤ)
      (A : ((ParentHistory × Time) × ℤ) × Bool × Bool → Bool),
      Measurable W ∧ Measurable A ∧ ∀ p : ParentHistory, good p.1.1 → ∀ t, t ≤ T → ∀ i,
        W ((p,t),i) = openOrigin u r t p i ∧
        ∀ E R, A (((p,t),i),E,R) = eligible u r t p i E R

def Eligibility : Prop :=
  EligibilityReaders ∧
  ∀ (u : ℝ) (r t : Time), r < t → ∀ p : ParentHistory, good p.1.1 → ∀ i,
    (¬ring p.1.1 i t → ancestor u r t p i = openOrigin u r t p i) ∧
    (ring p.1.1 i t →
      let z := slotAt p.1.1 i t
      ancestor u r t p i = openOrigin u r t p
        (i + proposedOffset u t p i (p.1.2 z) (p.2 z))) ∧
    (∀ E R, eligible u r t p i E R = true →
      ∃ j : ℤ, |j-i| ≤ 1 ∧ openOrigin u r t p j = 0) ∧
    (∀ K L, earlierMask p.1.1 t K L →
      testCandidate u r t p K i = testCandidate u r t p L i) ∧
    ∀ K, ring (portion true p.1.1 K) i t →
      (testCandidate u r t p K i = true ↔ ancestor u r t (maskedHistory p K true) i = 0)

end TetrominoDeposition.Cell
