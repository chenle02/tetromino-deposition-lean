/-
Le Chen. Joint law of the ordinary marked clocks and the proposals. For the fixed-fraction
meeting argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.StreamsTarget
public import Mathlib.Data.Nat.Nth
public import TetrominoDeposition.Cell.RetentionTarget
public import TetrominoDeposition.Cell.DescendantTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- In physical time potential launches arrive at rate two. -/
def candidates (n : Counts) : Counts := fun i t => n i (2*t)

/-- Each candidate is assigned to one of two streams. -/
def portion (e : Bool) (n : Counts) (K : Bits) : Counts :=
  stream e (candidates n) K

/-- Every mask, including one determined by a choice process, gives
a good history on the same event. Only an independent fair mask is
asserted to give two independent rate-one clocks. -/
def CandidateClocks.{v} : Prop :=
  (∀ n, good n →
    good (candidates n) ∧
    (∀ i t, ring (candidates n) i t ↔ ring n i (2*t)) ∧
    ∀ K : Bits,
      (∀ i t, portion true n K i t + portion false n K i t = candidates n i t) ∧
      ∀ e, good (portion e n K) ∧
        ∀ i t, ring (portion e n K) i t ↔
          ring (candidates n) i t ∧ K (i,leftLim (candidates n i) t) = e) ∧
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (K : Ω → Bits), MarkedClocks unitInterval.half P N K →
    let X := fun e ω => portion e (N ω) (K ω)
    (∀ e, RateOne P (X e)) ∧ IndepFun (X true) (X false) P

/-- Independent bits at every potential launch, indexed from zero. -/
def coinLaw (ρ : unitInterval) : Measure Bits :=
  Measure.infinitePi fun _ => bernoulliMeasure true false ρ

def richMask (K : Bits) : Prop :=
  ∀ i : ℤ, ∀ e : Bool, {j : ℕ | K (i,j) = e}.Infinite

/-- Index of the k-th candidate assigned to stream e at site i.
For missing slots the index is zero. -/
def originalSlot (K : Bits) (e : Bool) (i : ℤ) (k : ℕ) : ℕ :=
  Nat.nth (fun j => K (i,j) = e) k

def compress (K : Bits) (e : Bool) (B : Bits) : Bits :=
  fun z => B (z.1,originalSlot K e z.1 z.2)

/-- Splitting any mark array. At an actual launch the mark agrees
even for a dependent mask or one with empty rows. For a fixed rich
mask, splitting independent marks gives independent product laws. -/
def StreamMarks : Prop :=
  (∀ e, Measurable fun p : Bits × Bits => compress p.1 e p.2) ∧
  (∀ n, good n → ∀ K e B i t, ring (portion e n K) i t →
    compress K e B (i,leftLim (portion e n K i) t) =
      B (i,leftLim (candidates n i) t)) ∧
  (∀ᵐ K ∂coinLaw unitInterval.half, richMask K) ∧
  ∀ K, richMask K → ∀ ρ : unitInterval,
    MeasurePreserving (fun B => (compress K true B,compress K false B))
      (coinLaw ρ) ((coinLaw ρ).prod (coinLaw ρ))

open Retention

def keepMask (x : TrialField) : Bits := fun i => (x i).1
def extraMask (x : TrialField) : Bits := fun i => (x i).2

/-- Keep only the selected launches, with their marks and priorities. -/
def maskedHistory (p : ParentHistory) (K : Bits) (e : Bool) : ParentHistory :=
  ((portion e p.1.1 K,compress K e p.1.2),compress K e p.2)

def proposalData (p : ParentHistory) (x : TrialField) :=
  let K := keepMask x
  ((maskedHistory p K true,maskedHistory p K false),compress K false (extraMask x))

/-- Apply independent trial pairs to doubled candidate histories.
Recover two independent ordinary marked histories and an independent
array of extra success bits indexed by the discarded launches. -/
def ProposalLaw.{u} : Prop :=
  ∀ (α β δ : unitInterval)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B R : Ω → Bits), MarkedClocks α P N B → Priorities β P N B R →
    let H := fun ω => ((N ω,B ω),R ω)
    let μ := P.map H
    MeasurePreserving (fun p : Ω × TrialField => proposalData (H p.1) p.2)
      (P.prod (fieldLaw δ)) ((μ.prod μ).prod (coinLaw δ))

/-- All three parts of the candidate construction. The product law
concerns only the independent trial pairs before changing retentions. -/
def ProposalExperiment.{u} : Prop :=
  CandidateClocks.{u} ∧ StreamMarks ∧ ProposalLaw.{u}

end TetrominoDeposition.Cell
