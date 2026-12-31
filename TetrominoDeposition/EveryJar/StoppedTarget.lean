/-
Le Chen. T:line-variance (c), statement only. Accept proposals whose parent descends
from zero, until the density of the kept bits reaches two. The comparison on finite boxes and
the line. Book, Chapter 13 (E:jar-rate, L:jar-law).
-/
module

public import TetrominoDeposition.EveryJar.AncestryTarget
public import TetrominoDeposition.EveryJar.CandidateTarget
public import TetrominoDeposition.Cell.ChronologyTarget
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention

/-- The site that a launch of g at anchor a would choose, on the profile just before t. -/
def jarInput (X : JarHistory) (t : Time) (a : ℤ) (g : Mark) : ℤ :=
  a + jarOffset g (shift a (jarValue X.1 X.2 false t))

/-- Does the chosen site descend from zero just before t? -/
def jarEligible (X : JarHistory) (t : Time) (a : ℤ) (g : Mark) : Bool :=
  decide (jarAncestor X.1 X.2 false t (jarInput X t a g) = 0)

/-- Test the candidate at anchor a and time t, with its own mark, in the history kept by K. -/
def jarTest (X : JarHistory) (t : Time) (K : Bits) (a : ℤ) : Bool :=
  jarEligible (jarMasked X K true) t a (X.2 (slotAt (candidates X.1) a t))

/-- The ancestry after a launch is decided by the test before it. For each mark a descendant is the
chosen site of at most six anchors. The test at t reads only the bits of earlier candidates. -/
def JarEligibility : Prop :=
  (∀ T : Time, ∃ A : (JarHistory × Time) × ℤ × Mark → Bool, Measurable A ∧
    ∀ X : JarHistory, good X.1 → ∀ t, t ≤ T → ∀ a g, A ((X, t), a, g) = jarEligible X t a g) ∧
  ∀ X : JarHistory, good X.1 → ∀ t : Time,
    (∀ a g, fires X.1 X.2 a t g → ∀ j ∈ footprint g,
      (a + j ∈ jarDescendants X.1 X.2 true t ↔ jarEligible X t a g = true)) ∧
    (∀ (g : Mark) (Λ : Finset ℤ), ((Λ.filter fun a => jarEligible X t a g = true).card : ℕ∞) ≤
      6 * (jarDescendants X.1 X.2 false t).encard) ∧
    ∀ K L : Bits, earlierMask X.1 t K L → ∀ a, jarTest X t K a = jarTest X t L a

/-- The test of a listed candidate, in the history kept by K. -/
def jarSlot (T : Time) (X : JarHistory) (K : Bits) (z : Slot) : Bool :=
  jarTest X (stamp (candidates X.1) T z) K z.1

/-- The same test as a rule that reads the earlier outputs of the list J. -/
def jarRule (T : Time) (X : JarHistory) (J : List Slot) (K : Bits) (z : Slot) : Rule :=
  fun past => jarSlot T X (writeMask J K past.reverse) z

/-- Decide the candidates of J in order. An eligible one is also kept if its extra bit is true,
until the density reaches two. -/
def jarDecision (δ : unitInterval) (T : Time) (X : JarHistory) (J : List Slot) (x : TrialField) :
    State :=
  let K := exteriorMask J (keepMask x)
  run δ true (J.map (jarRule T X J K)) initial (J.map x)

/-- The bits after the decisions. Outside J they are the fair bits. -/
def jarChanged (δ : unitInterval) (T : Time) (X : JarHistory) (J : List Slot) (x : TrialField) :
    Bits :=
  writeMask J (exteriorMask J (keepMask x)) (jarDecision δ T X J x).past.reverse

def jarStopped (δ : unitInterval) (T : Time) (X : JarHistory) (J : List Slot) (x : TrialField) :
    Bool :=
  decide (2 ≤ (jarDecision δ T X J x).density)

/-- Count the eligible candidates of J, kept or not, in the ordinary history. -/
def jarEligibleCount (T : Time) (X : JarHistory) (J : List Slot) (x : TrialField) : ℕ :=
  (J.filter (jarSlot T X (keepMask x))).length

/-- For every good history and every value of the bits. Fair bits stay. An extra candidate is kept
only if it is eligible in the final history, and always if so and there is no stop. Given the
candidates, this is the finite stopped experiment of `Retention.StoppedTrials`. -/
def JarDecisions : Prop :=
  ∀ (Λ : Finset ℤ) (T : Time) (X : JarHistory), good X.1 →
  ∀ J : List Slot, chronology Λ 0 T X.1 J → ∀ δ : unitInterval,
    let M := jarChanged δ T X J
    (∀ (x : TrialField) (z : Slot),
      (keepMask x z = true → M x z = true) ∧
      (M x z = true → keepMask x z = true ∨
        z ∈ J ∧ extraMask x z = true ∧ jarSlot T X (M x) z = true) ∧
      (jarStopped δ T X J x = false → z ∈ J → extraMask x z = true →
        jarSlot T X (M x) z = true → M x z = true)) ∧
    ∀ G : Bits → ℝ, (∀ K, 0 ≤ G K) →
      Represents δ J (G ∘ keepMask) (G ∘ M) (fun x => (jarEligibleCount T X J x : ℝ))
        (fun x => if jarStopped δ T X J x then 1 else 0)

/-- The candidates at anchors in [-m,m] up to time T. -/
def jarBox (T : Time) (X : JarHistory) (m : ℕ) : List Slot :=
  readBox (Finset.Icc (-(m : ℤ)) m) 0 T X.1

/-- The eventual bits as the box grows. The default is not used on the event of `JarBoxRemoval`. -/
def jarLineMask (δ : unitInterval) (T : Time) (X : JarHistory) (x : TrialField) : Bits :=
  fun z => stable (fun m => jarChanged δ T X (jarBox T X m) x z) (keepMask x z)

def jarLineStopped (δ : unitInterval) (T : Time) (X : JarHistory) (x : TrialField) : Bool :=
  stable (fun m => jarStopped δ T X (jarBox T X m) x) false

/-- The accelerated history on the line, with accepted proposals counted as launches. -/
def jarAccelerated (δ : unitInterval) (T : Time) (X : JarHistory) (x : TrialField) : JarHistory :=
  jarMasked X (jarLineMask δ T X x) true

/-- One finite range of anchors, found from the clocks alone, serves all marks, parameters and
bits. Every box that contains it gives the decisions of the line. -/
def JarBoxRemoval.{u} : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    ∀ᵐ ω ∂P, ∀ T : Time, ∃ m : ℕ, ∀ Λ : Finset ℤ, Finset.Icc (-(m : ℤ)) m ⊆ Λ →
      ∀ (b : Marks) (δ : unitInterval) (x : TrialField),
        let X := (N ω, b)
        let J := readBox Λ 0 T (N ω)
        jarChanged δ T X J x = jarLineMask δ T X x ∧
        jarStopped δ T X J x = jarLineStopped δ T X x

/-- The expected cost in every box, the probability of a stop on the line, and the comparison of
every nonnegative test of the accelerated history with the ordinary law. -/
def JarStoppedLaw.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (δ : unitInterval) (T : Time)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
    let X := fun ω => (N ω, B ω)
    let Q := P.prod (fieldLaw δ)
    let A := fun p : Ω × TrialField => jarAccelerated δ T (X p.1) p.2
    let S := {p : Ω × TrialField | jarLineStopped δ T (X p.1) p.2 = true}
    (∀ Λ : Finset ℤ,
      let C := fun p : Ω × TrialField =>
        (jarEligibleCount T (X p.1) (readBox Λ 0 T (N p.1)) p.2 : ℝ)
      Integrable C Q ∧ (∫ p, C p ∂Q) ≤ 12 * (T : ℝ)) ∧
    NullMeasurableSet S Q ∧ Q.real S ≤ 192 * (δ : ℝ) ^ 2 * T ∧
    AEMeasurable A Q ∧
    ∀ F : JarHistory → ℝ≥0∞, Measurable F →
      (∫⁻ p, F (A p) ∂Q) ≤ 4 * ∫⁻ ω, F (X ω) ∂P

/-- C3 of T:line-variance (c) for every joint jar law. -/
def JarStoppedComparison.{u} : Prop :=
  JarEligibility ∧ JarDecisions ∧ JarBoxRemoval.{u} ∧ JarStoppedLaw.{u}

end TetrominoDeposition.EveryJar
