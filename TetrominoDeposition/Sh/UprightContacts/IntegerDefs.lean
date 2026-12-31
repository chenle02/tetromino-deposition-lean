/-
Le Chen. I5. Integer prices before the four residue classes. Book, Chapter 20. Adapted
from Q7.
-/
module

public import TetrominoDeposition.Sh.UprightContactMomentsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright

open Graphical

universe u

namespace IntegerContacts

/-- Each entry gives an anchor and its deterministic real offer. -/
abbrev Sources := List (ℤ × ℝ)

/-- Both lists are nonempty and every site of A is strictly left of every site of B. -/
def Separated (A B : Sources) : Prop :=
  A ≠ [] ∧ B ≠ [] ∧ ∀ x ∈ A, ∀ y ∈ B, x.1 < y.1

/-- D at backward age t − s. From output z.1 to site i the prefix uses
physical (s,t]. Missing passages stay at bottom even after adding the offer. -/
def arrivalScore (n : Counts) (t s : Time) (A : Sources) (i : ℤ) : WithBot ℝ :=
  A.toFinset.sup fun z => best (3/4) n full s t i z.1 + (z.2 : WithBot ℝ)

/-- The two scores after adding the integer price to B alone. -/
def priced (n : Counts) (t s : Time) (A B : Sources) (a i : ℤ) : WithBot ℝ × WithBot ℝ :=
  (arrivalScore n t s A i, arrivalScore n t s B i + ((a : ℝ) : WithBot ℝ))

/-- Opposite colours, in either order. Only reached sites have a colour.
A tie at a reached site belongs to A. -/
def opposite (p q : WithBot ℝ × WithBot ℝ) : Prop :=
  (p.1 ≠ ⊥ ∧ p.2 ≤ p.1 ∧ q.1 < q.2) ∨ (q.1 ≠ ⊥ ∧ q.2 ≤ q.1 ∧ p.1 < p.2)

/-- Ψ_i + φ(i). The free continuation uses physical (0,s], including a ring at s. -/
def total (n : Counts) (t s : Time) (A B : Sources) (a i : ℤ) : WithBot ℝ :=
  let p := priced n t s A B a i
  max p.1 p.2 + (score (3/4) n full i (Cell.initialWindow s) .output 0 : WithBot ℝ)

/-- E at age t − s. Comparing to every site tests both neighbours against
the same global optimum Mᵃ, with equality allowed at the tolerance h. -/
def Contact (n : Counts) (t s : Time) (A B : Sources) (a : ℤ) (h : ℝ) : Prop :=
  let p := priced n t s A B a
  let V := total n t s A B a
  ∃ i : ℤ, opposite (p i) (p (i + 1)) ∧
    ∀ k : ℤ, V k ≤ V i + (h : WithBot ℝ) ∧ V k ≤ V (i + 1) + (h : WithBot ℝ)

/-- 𝒥(h) on one clock record. Integrate in physical cut time s, then sum
over prices. A contact contributes once regardless of its witnesses. -/
def contactTime (n : Counts) (t : Time) (A B : Sources) (h : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, ∫⁻ s in Ioc (0 : ℝ) (t : ℝ),
    {u : ℝ | Contact n t u.toNNReal A B a h}.indicator (fun _ => (1 : ℝ≥0∞)) s

end IntegerContacts

open IntegerContacts

/-- **Integer prices in I5.** For each positive integer order the same constants
serve all clock spaces, durations, finite lists, offers and tolerances h ≥ 1.
The moment is of the whole price sum on a single record. -/
def IntegerMoments : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t →
      ∀ A B : Sources, Separated A B → ∀ h : ℝ, 1 ≤ h →
        (∀ a : ℤ, NullMeasurableSet {z : Ω × ℝ | Contact (N z.1) t z.2.toNNReal A B a h}
          (P.prod (volume.restrict (Ioc (0 : ℝ) (t : ℝ))))) ∧
        AEMeasurable (fun ω => contactTime (N ω) t A B h) P ∧
        (∫⁻ ω, contactTime (N ω) t A B h ^ j ∂P) ≤
          ENNReal.ofReal (C * Real.exp (C * h ^ (1 - η)))

end TetrominoDeposition.Sh.Upright
