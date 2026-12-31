/-
Le Chen. T:sh-order, I5. Contact moments for the upright bar, L:sh-i5. Book, Chapter 20,
proof, with the event E_r(a,h). Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightScalesTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.Contacts

open Graphical

universe u

/-- Each entry gives a site and its deterministic real offer. -/
abbrev Sources := List (ℤ × ℝ)

/-- Both lists are nonempty and every site of A is strictly left of every site of B. -/
def Separated (A B : Sources) : Prop :=
  A ≠ [] ∧ B ≠ [] ∧ ∀ x ∈ A, ∀ y ∈ B, x.1 < y.1

/-- The best arrival at site i at backward age t - s, offers included, or ⊥ if i is not reached.
The arrivals use the clocks on (s,t]. -/
def arrival (n : Counts) (t s : Time) (A : Sources) (i : ℤ) : WithBot ℝ :=
  A.toFinset.sup fun z => best (3/4) n full s t i z.1 + (z.2 : WithBot ℝ)

/-- The two arrivals after adding the price a/4 to B alone. -/
def priced (n : Counts) (t s : Time) (A B : Sources) (a i : ℤ) : WithBot ℝ × WithBot ℝ :=
  (arrival n t s A i, arrival n t s B i + (((a : ℝ) / 4 : ℝ) : WithBot ℝ))

/-- Opposite labels, in either order. Only reached sites have a label, and a tie is left. -/
def Opposite (p q : WithBot ℝ × WithBot ℝ) : Prop :=
  (p.1 ≠ ⊥ ∧ p.2 ≤ p.1 ∧ q.1 < q.2) ∨ (q.1 ≠ ⊥ ∧ q.2 ≤ q.1 ∧ p.1 < p.2)

/-- The best priced arrival at i with the free continuation, which uses the clocks on (0,s]. -/
def total (n : Counts) (t s : Time) (A B : Sources) (a i : ℤ) : WithBot ℝ :=
  let p := priced n t s A B a i
  max p.1 p.2 + (score (3/4) n full i (Cell.initialWindow s) .output 0 : WithBot ℝ)

/-- E_r(a/4,h) at age r = t - s. Two adjacent sites have opposite labels and both totals are
within h of the optimum over all sites. -/
def Contact (n : Counts) (t s : Time) (A B : Sources) (a : ℤ) (h : ℝ) : Prop :=
  let p := priced n t s A B a
  let V := total n t s A B a
  ∃ i : ℤ, Opposite (p i) (p (i + 1)) ∧
    ∀ k : ℤ, V k ≤ V i + (h : WithBot ℝ) ∧ V k ≤ V (i + 1) + (h : WithBot ℝ)

/-- The contact time on one clock record, summed over the prices a/4, a an integer. -/
def time (n : Counts) (t : Time) (A B : Sources) (h : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, ∫⁻ s in Ioc (0 : ℝ) (t : ℝ),
    {u : ℝ | Contact n t u.toNNReal A B a h}.indicator (fun _ => (1 : ℝ≥0∞)) s

/-- E:sh-bar-contact-I5. For each order j the same constants serve all clocks, durations, lists,
offers and h ≥ 1. -/
def Moments : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t →
      ∀ A B : Sources, Separated A B → ∀ h : ℝ, 1 ≤ h →
        (∀ a : ℤ, NullMeasurableSet {z : Ω × ℝ | Contact (N z.1) t z.2.toNNReal A B a h}
          (P.prod (volume.restrict (Ioc (0 : ℝ) (t : ℝ))))) ∧
        AEMeasurable (fun ω => time (N ω) t A B h) P ∧
        (∫⁻ ω, time (N ω) t A B h ^ j ∂P) ≤
          ENNReal.ofReal (C * Real.exp (C * h ^ (1 - η)))

end TetrominoDeposition.Sh.Upright.Contacts

namespace TetrominoDeposition.Sh

/-- The conclusion of L:sh-i5. -/
def UprightContactMoments.{u} : Prop := Upright.Contacts.Moments.{u}

/-- **I5, L:sh-i5**, from I1, I2, I3 and I4. -/
def UprightContactsFromScales.{u} : Prop :=
  UprightGrowth.{u} → UprightStationary.{u} → UprightMeanPower.{u} → Upright.Tilts.NearZero.{u} →
    UprightEnvelope.{u} → UprightSecants.{u} → UprightContactMoments.{u}

end TetrominoDeposition.Sh
