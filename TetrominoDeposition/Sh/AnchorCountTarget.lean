/-
Le Chen. A4 for nested square boxes. Statement only. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.RefillTarget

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

namespace AnchorTestCount

variable {Ω : Type u} [MeasurableSpace Ω]

def rect (d : Data) (S : Scales) (r : ℝ) (z : Cut) (i : ℤ) (t : Time) : Prop :=
  let a := (d.T:ℝ) - t
  a ∈ Icc (z.1-3*r) (z.1+3*r) ∧ |(i:ℝ)-z.2| ≤ 4*S.W (6*r)

def box (d : Data) (S : Scales) (D r : ℝ) (z : Cut) : Refill.Box :=
  ⟨d,z,r,S.W r,S.B r,D⟩

def Active (d : Data) (r : ℝ) (z : Cut) : Prop :=
  51*r ≤ z.1 ∧ z.1+45*r ≤ d.T

/-- At the R4 spacings the A4 packing number is bounded absolutely. -/
def Packed (d : Data) (S : Scales) (r : ℝ) (I : Finset Cut) : Prop :=
  (∀ z ∈ I, Active d r z) ∧ ∀ z ∈ I, ∀ y ∈ I, z ≠ y →
    r/8 ≤ |z.1-y.1| ∨ S.W r ≤ |(z.2:ℝ)-y.2|

def Off (N : Ω → Counts) (R : ℤ → Time → Prop) (f : Ω → ℝ≥0∞) : Prop :=
  ∃ F : Counts → ℝ≥0∞, Measurable F ∧ f = F ∘ N ∧
    ∀ m n, good m → good n → (∀ i t, ¬R i t → (ring m i t ↔ ring n i t)) → F m = F n

def region (Q : Refill.Box) (i : ℤ) (t : Time) : Prop :=
  Q.inside 0 ((Q.d.T:ℝ)-t) i

def hit (N : Ω → Counts) (E : Set Counts) (ω : Ω) : ℝ≥0∞ :=
  E.indicator (fun _ => 1) (N ω)

/-- The conditional probability under a fresh filling, specified by
its integral against exterior weights and a lower test on sections. -/
def Redraw (P : Measure Ω) (N : Ω → Counts) : Prop :=
  ∀ Q : Refill.Box, ∀ E : Set Counts, MeasurableSet E →
    ∃ k : Ω → ℝ≥0∞, Measurable k ∧ Off N (region Q) k ∧
      (∀ f, Measurable f → Off N (region Q) f →
        (∫⁻ ω, f ω * k ω ∂P) = ∫⁻ ω, f ω * hit N E ω ∂P) ∧
      ∀ᵐ ω ∂P, ∀ H : Set Ω, MeasurableSet H →
        (∀ y ∈ H, ∃ n ∈ E, Q.Filled (N ω) (N y) n) → P H ≤ k ω

def Local (R : ℤ → Time → Prop) (G : Set Counts) : Prop :=
  ∀ m n, good m → good n → (∀ i t, R i t → (ring m i t ↔ ring n i t)) →
    (m ∈ G ↔ n ∈ G)

def Law (S : Scales) (v : ℝ) : Prop :=
  ∀ C : ℝ, 10 ≤ C → ∃ K r₀ : ℝ, 0 < K ∧ 1 ≤ r₀ ∧
    ∀ r : ℝ, r₀ ≤ r → ∀ d : Data, ∀ D : ℝ, 30 ≤ D →
    ∃ G E : Cut → Set Counts,
      (∀ z, MeasurableSet (G z) ∧ Local (rect d S r z) (G z) ∧ MeasurableSet (E z) ∧
        (Active d r z → ∀ n, good n → (n ∈ E z ↔ n ∈ G z ∧ (box d S D r z).Encounter S n v C))) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        (∀ z, Active d r z → 9/10 ≤ P.real {ω | N ω ∈ G z}) ∧
        ∀ I : Finset Cut, Packed d S r I →
        ∀ f, Measurable f → Off N (fun i t => ∃ z ∈ I, rect d S r z i t) f →
          (∫⁻ ω, f ω * (∑ z ∈ I, hit N (E z) ω)^2 ∂P) ≤
            ENNReal.ofReal K * ∫⁻ ω, f ω ∂P

end AnchorTestCount

/-- A4 at moment two and failure probability 1/10, with the exterior
integration rule on the same physical clocks. -/
def AnchorCount : Prop :=
  (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → AnchorTestCount.Redraw P N) ∧
  ∀ g S, Cuts.Speed.{u} g → Scales.Physical S g → AnchorTestCount.Law.{u} S (g 0)

end TetrominoDeposition.Sh
