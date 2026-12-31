/-
Le Chen. V.3 for nested square boxes. Statement only. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorCountTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh

open Graphical Shells Anchor Exchange Cuts Refill
open Shells.Variables (Scales radius)

universe u

namespace AnchorCylinder

open AnchorTestCount

/-- Score on a full history. Only the portion inside the time strip
is confined. Both exterior ends range freely subject to the offer. -/
def Scored (Q : Refill.Box) (n : Counts) (J : Bool) (p : History) (a : ℝ) : Prop :=
  path n (pre Q.d.T) (post 0) p ∧ fromList (listOf Q.d J) p a ∧
    confined Q.d p Q.b.1 (6*Q.r) Q.b.2 (Q.D*Q.W)

/-- Joint exterior prices in variational form. The competitors may
choose different endpoints on either face and use the full width.
The tested history has one unit of spatial margin. -/
def Retained (Q : Refill.Box) (n : Counts) (J : Bool) (h : ℝ) (p : History) : Prop :=
  (∃ a, Scored Q n J p a ∧ ∀ q b, Scored Q n J q b → b-a ≤ h) ∧
    confined Q.d p Q.b.1 (6*Q.r) Q.b.2 ((Q.D-1)*Q.W)

/-- Test both faces. The meeting interval is open, inside the
central strip, so a meeting only at an endpoint does not suffice. -/
def Pass (Q : Refill.Box) (w : ℝ) (p q : History) : Prop :=
  (∀ c, band Q.d Q.b.1 (4.5*Q.r) c → |(p.site c:ℝ)-q.site c| ≤ w*Q.W) ∧
  (∀ a : ℝ, Q.b.1-4.5*Q.r ≤ a → a+Q.r/100 ≤ Q.b.1+4.5*Q.r →
    ∃ c, p.MeetsAt q none c ∧ age Q.d c ∈ Ioo a (a+Q.r/100))

def Fail (Q : Refill.Box) (n : Counts) (σ w : ℝ) : Prop :=
  ∃ J p q, Retained Q n J (σ*Q.B) p ∧ Retained Q n J (σ*Q.B) q ∧ ¬ Pass Q w p q

/-- One event for the two lists, tested against all exterior weights.
The tolerance and starting radius precede the horizon and offers. -/
def Inside (S : Scales) : Prop :=
  ∀ D τ w : ℝ, 30 ≤ D → 0 < τ → 0 < w →
    ∃ σ r₀ : ℝ, 0 < σ ∧ 1 ≤ r₀ ∧
    ∀ r : ℝ, r₀ ≤ r → ∀ (d : Data) (z : Cut), Active d r z →
      let Q := AnchorTestCount.box d S D r z
      ∃ F : Set Counts, MeasurableSet F ∧ (∀ n, good n → (n ∈ F ↔ Fail Q n σ w)) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          ∀ f, Measurable f → Off N (region Q) f →
            (∫⁻ ω, f ω * hit N F ω ∂P) ≤ ENNReal.ofReal τ * ∫⁻ ω, f ω ∂P

end AnchorCylinder

def AnchorInterior : Prop :=
  ∀ g S, Cuts.Speed.{u} g → Scales.Physical S g → AnchorCylinder.Inside.{u} S

end TetrominoDeposition.Sh
