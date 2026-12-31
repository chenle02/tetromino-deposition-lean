/-
Le Chen, T:tt-order, milestone 1. Conditional result at two deterministic cuts. Book, Chapter
16.
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*}

/-- The original two pairs of truncated weights. False denotes copy 1, true copy 2. -/
abbrev Weights (Ω : Type*) := Ω → Bool → ℝ × ℝ

def signed (w : Weights Ω) (ω : Ω) : ℝ :=
  (w ω false).1 * (w ω true).2 - (w ω false).2 * (w ω true).1

def mass (w : Weights Ω) (ω : Ω) : ℝ :=
  ((w ω false).1 + (w ω false).2) * ((w ω true).1 + (w ω true).2)

/-- One deterministic radius. Ω contains both originals. F fills both holes.
The two indices of value are the exterior and interior copies, in that order. -/
structure Radius (Ω F : Type*) where
  swap : Ω → Ω
  fill : Ω → F → Ω
  flip : F → F
  shell : Set Ω
  windows : Bool → Set Ω
  value : Ω → Bool → Bool → ℝ × ℝ

variable [MeasurableSpace Ω] [MeasurableSpace F]

/-- J requires both matches, hence all four assignments. -/
def Radius.joint (r : Radius Ω F) : Set Ω := {ω | ∀ i, ω ∈ r.windows i}

/-- Conditional inputs at a fixed radius, prior to choosing any radius. -/
structure FixedLaws (P : Measure Ω) (ν : Measure F) (w : Weights Ω)
    (r : Radius Ω F) : Prop where
  swap_law : MeasurePreserving r.swap P P
  swap_twice : Involutive r.swap
  fill_law : MeasurePreserving (uncurry r.fill) (P.prod ν) P
  overwrite : ∀ ω a b, r.fill (r.fill ω a) b = r.fill ω b
  flip_law : MeasurePreserving r.flip ν ν
  commute : ∀ ω a, r.fill (r.swap ω) (r.flip a) = r.swap (r.fill ω a)
  shell_meas : MeasurableSet r.shell
  shell_swap : ∀ ω, r.swap ω ∈ r.shell ↔ ω ∈ r.shell
  windows_meas : ∀ i, MeasurableSet (r.windows i)
  permute : ∀ ω i, r.swap ω ∈ r.windows i ↔ ω ∈ r.windows (!i)
  original : ∀ᵐ ω ∂P, ∀ k, r.value ω k k = w ω k
  assign : ∀ᵐ ω ∂P, ∀ k i, r.value (r.swap ω) k i = r.value ω k (!i)
  agree : ∀ᵐ ω ∂P, ω ∈ r.joint → ∀ i, r.value ω false i = r.value ω true i

/-- A later radius acts inside the earlier holes and preserves the earlier shell test. -/
def Nested (r s : Radius Ω F) : Prop :=
  (∀ ω a, r.fill (s.swap ω) a = r.fill ω a) ∧
  (∀ ω, s.swap ω ∈ r.shell ↔ ω ∈ r.shell)

variable (ν : Measure F)

/-- The actual shell test and zero probability of a bad refilling. -/
def good (r : Radius Ω F) : Set Ω :=
  r.shell ∩ {ω | ν {a | r.fill ω a ∈ r.shell \ r.joint} = 0}

def first : List (Radius Ω F) → Ω → Option (Radius Ω F)
  | [], _ => none
  | r :: rs, ω => if ω ∈ good ν r then some r else first rs ω

def exchange (rs : List (Radius Ω F)) (ω : Ω) : Ω :=
  match first ν rs ω with
  | none => ω
  | some r => r.swap ω

def stopped (rs : List (Radius Ω F)) : Set Ω := {ω | first ν rs ω ≠ none}

/-- Conditional finite exchange. No adaptive law or small failure mass is assumed. -/
def ConditionalExchange.{u,v} : Prop :=
  ∀ (Ω : Type u) (F : Type v) [MeasurableSpace Ω] [MeasurableSpace F]
    (P : Measure Ω) (ν : Measure F) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (w : Weights Ω) (rs : List (Radius Ω F)),
    (∀ r ∈ rs, FixedLaws P ν w r) → rs.Pairwise Nested →
    (∀ᵐ ω ∂P, ∀ k, 0 ≤ (w ω k).1 ∧ 0 ≤ (w ω k).2) →
    Integrable (signed w) P → Integrable (mass w) P →
    (∀ r ∈ rs, MeasurableSet (good ν r) ∧
      (∀ ω, r.swap ω ∈ good ν r ↔ ω ∈ good ν r) ∧
      (∀ᵐ ω ∂P, ω ∈ good ν r → ω ∈ r.joint)) ∧
    rs.Pairwise (fun r s => ∀ ω, s.swap ω ∈ good ν r ↔ ω ∈ good ν r) ∧
    MeasurableSet (stopped ν rs) ∧
    (∀ ω, first ν rs (exchange ν rs ω) = first ν rs ω) ∧
    Involutive (exchange ν rs) ∧ MeasurePreserving (exchange ν rs) P P ∧
    (∀ᵐ ω ∂P, ω ∈ stopped ν rs → ∀ k, w (exchange ν rs ω) k = w ω (!k)) ∧
    (∫ ω in stopped ν rs, signed w ω ∂P) = 0 ∧
    |∫ ω, signed w ω ∂P| ≤ ∫ ω in (stopped ν rs)ᶜ, mass w ω ∂P

end TetrominoDeposition.Ordered
