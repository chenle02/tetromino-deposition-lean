/-
Le Chen. T:sh-order, SQ1 Q1, L1 and L2 of E:sh-equilibrium-1. Book, Chapter 20. For the marked
mass and repeated launches see Chapter 13. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorGrowthTarget
public import TetrominoDeposition.Cell.MeetingTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh

open Graphical Cell Cell.Retention

universe u

/-- The leftmost maximizing input, in offsets from the output.
All three exits pay one, even on a tie between a stay and a move. -/
def anchorChoice (v : Profile ℝ) : ℤ :=
  if v 0 ≤ v (-1) ∧ v 1 ≤ v (-1) then -1 else if v 1 ≤ v 0 then 0 else 1

/-- The choice for an actual or hypothetical ring at i uses the strict past. -/
def anchorOffset (u : ℝ) (s : Time) (n : Counts) (i : ℤ) : ℤ :=
  anchorChoice (fun c => leftLim (fun t => xi 1 n t u (i + c)) s)

def anchorParents (u : ℝ) (T : Time) (n : Counts) : Parents :=
  fun z => anchorOffset u (stamp n T z) n z.1

/-- Site at time r of the path from y at time T. Include the ring at T,
and leave any ring at r in the earlier history. -/
def anchorAncestor (u : ℝ) (r T : Time) (n : Counts) (y : ℤ) : ℤ :=
  (selected n (anchorParents u T n) (Ioc r T) y).2.1

def anchorDescendants (u : ℝ) (r T : Time) (n : Counts) : Set ℤ :=
  {y | anchorAncestor u r T n y = 0}

/-- L1. The selected word earns its length. The integer reward field of
Cell.selected counts stays only and does not enter the anchor score.
An open upper cut permits the same test immediately before a ring. -/
def AnchorParentSelection : Prop :=
  ∀ n : Counts, good n → ∀ (u : ℝ) (T : Time),
    let C := anchorParents u T n
    Legal full C ∧
    (∀ (r t : Time), r ≤ t → t ≤ T → ∀ w : Set Time, Ioo r t ⊆ w → w ⊆ Ioc r t →
      ∀ y : ℤ,
        let p := selected n C w y
        let H := xi 1 n r u
        moves 1 n full r y w p.1 p.2.1 p.1.length ∧
        ∀ cs x q, moves 1 n full r y w cs x q →
          H x + q ≤ H p.2.1 + p.1.length ∧
          (H x + q = H p.2.1 + p.1.length → p.2.1 ≤ x)) ∧
    ∀ r : Time, r ≤ T →
      Monotone (anchorAncestor u r T n) ∧
      ∀ y : ℤ,
        xi 1 n T u y = xi 1 n r u (anchorAncestor u r T n y) +
          (selected n C (Ioc r T) y).1.length ∧
        ∀ d : ℤ,
          xi 1 (shift d n) T u (y-d) = xi 1 n T u y - u * d ∧
          anchorAncestor u r T (shift d n) (y-d) = anchorAncestor u r T n y - d

/-- L1. The clock law is invariant under translation. E:jar-mass and
E:jar-ancestors apply to the real sloped line and singleton outputs. -/
def AnchorDescendantMass : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    (∀ d : ℤ, IdentDistrib (shift d ∘ N) N P P) ∧
    ∀ (u : ℝ) (r T : Time), r ≤ T →
      let Z := anchorAncestor u r T ∘ N
      let D := anchorDescendants u r T ∘ N
      AEMeasurable Z P ∧
      (∀ᵐ ω ∂P, (D ω).Finite ∧ OrdConnected (D ω)) ∧
      (∀ U : Counts → ℝ≥0∞, Measurable U →
        (∫⁻ ω, ∑' y : ℤ, (D ω).indicator (fun i => U (shift i (N ω))) y ∂P) =
          ∫⁻ ω, U (N ω) ∂P) ∧
      Integrable (fun ω => ((D ω).ncard : ℝ)) P ∧
      (∫ ω, ((D ω).ncard : ℝ) ∂P) = 1 ∧
      ∀ j : ℕ,
        Integrable (fun ω => ((min (D ω).ncard j : ℕ) : ℝ)) P ∧
        (∫ ω, ((min (D ω).ncard j : ℕ) : ℝ) ∂P) = P.real {ω | Z ω 0 ≠ Z ω j}

/-- All ordinary decisions, latest first. A slot gives the ringing
output and its pre-ring count, including decisions that stay put. -/
def anchorVisits (u : ℝ) (n : Counts) : Set Time → ℤ → List Slot → Prop
  | w, y, [] => ∀ v ∈ w, ¬ring n y v
  | w, y, z::zs => ∃ v ∈ w, ring n y v ∧
      (∀ t ∈ w, ring n y t → t ≤ v) ∧ z = slotAt n y v ∧
      anchorVisits u n (w ∩ Iio v) (y + anchorOffset u v n y) zs

/-- Only the slot and gap arithmetic of Cell.repeats is used. Both
streams have constant type and priority, so every success matches. -/
def anchorHistory (n : Counts) : ParentHistory := ((n, full), fun _ => false)

def anchorRepeats (n d : Counts) (X : Bits) (r T : Time) (l : List Slot) : ℕ :=
  repeats (anchorHistory n) (anchorHistory d) X r T l

/-- The input chosen by a hypothetical ring descends from site zero
at r, as tested just before s in the accelerated history. -/
def anchorEligible (u : ℝ) (r s : Time) (a : Counts) (i : ℤ) : Prop :=
  (selected a (anchorParents u s a) (Ioo r s) (i + anchorOffset u s a i)).2.1 = 0

/-- Common ordinary rings n and a disjoint proposal stream d. Until
the cutoff σ the accelerated history a also takes every eligible
successful proposal in the box. There are no changes before or at r. -/
def AnchorAcceleration (Λ : Finset ℤ) (u : ℝ) (r σ T : Time) (n d a : Counts)
    (X : Bits) : Prop :=
  (∀ s ≤ T, ∀ i j, ring n i s → ¬ring d j s) ∧
  ∀ s ≤ T, ∀ i,
    ring a i s ↔ ring n i s ∨
      (s ∈ Ioc r σ ∧ i ∈ Λ ∧ ring d i s ∧ X (slotAt d i s) = true ∧
        anchorEligible u r s a i)

/-- L2. Measurable versions agree simultaneously on good counts. -/
def AnchorRepeatReaders : Prop :=
  ∀ (u : ℝ) (r T : Time), r ≤ T → ∀ y : ℤ,
    ∃ (L : Counts → List Slot) (G : (Counts × Counts) × Bits → ℕ),
      (∀ l, MeasurableSet {n | L n = l}) ∧ Measurable G ∧
      ∀ n : Counts, good n →
        (∀ l, anchorVisits u n (Ioc r T) y l ↔ L n = l) ∧
        ∀ d : Counts, good d → ∀ X, G ((n,d),X) = anchorRepeats n d X r T (L n)

/-- L2. Height and mark comparison persist after a stop. Before it,
each successful repeat along a marked path adds at least one. -/
def AnchorRepeatGain : Prop :=
  ∀ (Λ : Finset ℤ) (u : ℝ) (r σ T : Time), r ≤ σ → σ ≤ T →
  ∀ (n d a : Counts) (X : Bits), good n → good d → good a →
    AnchorAcceleration Λ u r σ T n d a X →
    ∀ t ∈ Icc r T, ∀ y : ℤ,
      xi 1 n t u y ≤ xi 1 a t u y ∧
      (anchorAncestor u r t n y = 0 ∨ xi 1 n t u y < xi 1 a t u y →
        anchorAncestor u r t a y = 0) ∧
      (t ≤ σ → anchorAncestor u r t n y = 0 →
        ∀ l, anchorVisits u n (Ioc r t) y l → (∀ z ∈ l, z.1 ∈ Λ) →
          xi 1 n t u y + anchorRepeats n d X r t l ≤ xi 1 a t u y)

def AnchorPathRepeats : Prop := AnchorRepeatReaders ∧ AnchorRepeatGain

/-- L2. Fix the ordinary list before drawing the proposals and the
independent success bits. The gaps cover at least half the age. -/
def AnchorRepeatTail : Prop :=
  ∀ (δ : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : Ω → Counts), Clocks P D →
    ∀ (r T : Time), r ≤ T → ∀ (u : ℝ) (n : Counts), good n →
    ∀ y l, anchorVisits u n (Ioc r T) y l →
      let k := (T : ℝ) - r
      k / 2 ≤ (lastVisit (anchorHistory n) r T l : ℝ) - r →
      ∀ b : ℝ, 0 ≤ b → 32 * (1 + b) ≤ (δ : ℝ) * k →
        (P.prod (coinLaw δ)).real {z | (anchorRepeats n (D z.1) z.2 r T l : ℝ) ≤ b} ≤ 1/4

/-- L2. A deterministic real interval at the origin controls the
chance of distinct starting sites. No accelerated law is assumed. -/
def AnchorFixedMeeting : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N →
    ∀ t : Time, 2 ≤ t → ∀ (u : ℝ) (j : ℕ), 1 ≤ j →
    ∀ a b η : ℝ, 0 ≤ b → P.real {ω | anchorScore N t u 0 ω ∉ Icc a (a+b)} ≤ η →
      P.real {ω | anchorAncestor u 0 t (N ω) 0 ≠ anchorAncestor u 0 t (N ω) j} ≤
        C * (η + (j : ℝ) * (1 + b) ^ 2 / t)

/-- L2. The interval centred at the mean has total length K(1+L).
The integrability clause gives the intended meaning to both means. -/
def AnchorCenteredMiss : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ (t : Time) (u : ℝ),
    Integrable (anchorScore N t u 0) P ∧
    ∀ K : ℝ, 0 < K →
      let b := K * (1 + anchorMad P N t u)
      let a := anchorMean P N t u - b / 2
      P.real {ω | anchorScore N t u 0 ω ∉ Icc a (a+b)} ≤ 2 / K

/-- L2 to L7, Chapter 20. One constant works for all slopes, clock spaces and ages. The two
outputs share the entire parent rule. -/
def AnchorMeeting : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N →
    ∀ t : Time, 2 ≤ t → ∀ (u : ℝ) (j : ℕ), 1 ≤ j →
      (j : ℝ) ≤ c₁ * t / (1 + anchorMad P N t u) ^ 2 →
      3/4 ≤ P.real {ω | anchorAncestor u 0 t (N ω) 0 = anchorAncestor u 0 t (N ω) j}

def AnchorL1 : Prop := AnchorParentSelection ∧ AnchorDescendantMass.{u}

def AnchorL2 : Prop :=
  AnchorPathRepeats ∧ AnchorRepeatTail.{u} ∧ AnchorFixedMeeting.{u} ∧
    AnchorCenteredMiss.{u} ∧ AnchorMeeting.{u}

end TetrominoDeposition.Sh
