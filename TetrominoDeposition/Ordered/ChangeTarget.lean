/-
Le Chen. Conditional changes in P:tt-exchange, Book, Chapter 16.
-/
module

public import TetrominoDeposition.Ordered.SelectionTarget

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F A : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace A]

/-- Fixed extra randomness A for the change Ξ. The relation arrays
requires agreement in the two original assignments up to constants. -/
structure Attempt (Ω A : Type*) where
  output : Ω × A → Ω
  outer : Set Ω
  guard : Set Ω
  arrays : Set (Ω × Ω)
  ready : Set Ω

def safe (ν : Measure F) (r : Radius Ω F) : Set Ω :=
  {x | ν {a | r.fill x a ∈ r.shell \ r.joint} = 0}

def chance (ρ : Measure A) (S : Set (Ω × A)) (x : Ω) :=
  ρ {a | (x, a) ∈ S}

namespace Attempt

variable (d : Attempt Ω A)

def guardTest (ρ : Measure A) (q : ℝ) : Set Ω :=
  d.guard ∩ {x | chance ρ (d.output ⁻¹' d.guardᶜ) x ≤ ENNReal.ofReal q}

/-- K before restricting the input. -/
def pass (ν : Measure F) (r : Radius Ω F) : Set (Ω × A) :=
  {z | d.output z ∈ safe ν r ∧ d.output z ∈ d.guard ∧ (z.1, d.output z) ∈ d.arrays}

def exterior (ν : Measure F) (ρ : Measure A) (q : ℝ) (r : Radius Ω F) : Set Ω :=
  d.outer ∩ d.guard ∩ {x | ENNReal.ofReal q ≤ chance ρ (d.pass ν r) x}

def candidate (ρ : Measure A) (q : ℝ) (r : Radius Ω F) : Set Ω :=
  r.shell ∩ d.outer ∩ d.guardTest ρ q ∩ d.ready

end Attempt

/-- Local inputs before testing for a successful change. The event H may
depend on the input. No measurable selection of witnesses is assumed. -/
structure AttemptLaws (P : Measure Ω) (ν : Measure F) (ρ : Measure A)
    (w : Weights Ω) (U : Set Ω) (C q : ℝ) (r : Radius Ω F) (d : Attempt Ω A) : Prop where
  output_meas : Measurable d.output
  outer_meas : MeasurableSet d.outer
  guard_meas : MeasurableSet d.guard
  arrays_meas : MeasurableSet d.arrays
  density : (P.prod ρ).map d.output ≤ ENNReal.ofReal C • P
  inner : ∀ᵐ z ∂P.prod ρ, z.1 ∈ r.shell → d.output z ∈ r.shell
  original : ∀ᵐ z ∂P.prod ρ, z.1 ∈ U → z.1 ∈ r.shell → z.1 ∈ d.outer →
    (z.1, d.output z) ∈ d.arrays → d.output z ∈ r.joint → w z.1 = w (d.output z)
  matching : ∀ x ∈ U, x ∈ r.shell → x ∈ d.outer → x ∈ d.ready →
    ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal (2 * q) ≤ ρ H ∧
      ∀ a ∈ H, (x, d.output (x, a)) ∈ d.arrays ∧
        ∀ᵐ f ∂ν, r.fill (d.output (x, a)) f ∈ r.shell →
          r.fill (d.output (x, a)) f ∈ r.joint

/-- Conditions at individual radii, before any list is chosen.
The miss budget refers only to input tests, including the guard. -/
structure AttemptFamily (P : Measure Ω) (ν : Measure F) (ρ : Measure A)
    (w : Weights Ω) (B : Blocks Ω F J b) (d : Fin J → Fin b → Attempt Ω A)
    (U : Set Ω) (C q : ℝ) : Prop where
  fixed : ∀ j k, FixedLaws P ν w (B.atRadius j k)
  nested : ∀ i j, i < j → ∀ a k, Nested (B.atRadius i a) (B.atRadius j k)
  typical : MeasurableSet U
  local_laws : ∀ j k, AttemptLaws P ν ρ w U C q (B.atRadius j k) (d j k)
  trial : ∀ j k, B.trial j k =
    (B.atRadius j k).shell ∩ (d j k).exterior ν ρ q (B.atRadius j k)
  budget : ∀ x ∈ U, 4 * (∑ j, ∑ k,
    if x ∈ (d j k).candidate ρ q (B.atRadius j k) then (0 : ℝ) else 1) ≤ (J : ℝ) * b
  earlier : ∀ j k, ∀ᵐ z ∂P.prod ρ, z.1 ∈ (d j k).guard →
    (d j k).output z ∈ (d j k).guard → ∀ i : Fin J, i < j → ∀ a : Fin b,
    let y := (d j k).output z
    let r := B.atRadius i a
    (∀ f, r.fill z.1 f = r.fill y f) ∧ (z.1 ∈ r.shell ↔ y ∈ r.shell) ∧
    (z.1 ∈ (d i a).exterior ν ρ q r ↔ y ∈ (d i a).exterior ν ρ q r)

/-- Conditional construction of the weighted changes, together with the
one-radius guard estimate. Use q = p/2. -/
def ConditionalChanges.{u,v,s} : Prop :=
  ∀ (Ω : Type u) (F : Type v) (A : Type s)
    [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace A]
    (P : Measure Ω) (ν : Measure F) (ρ : Measure A)
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (w : Weights Ω) (J b : ℕ) (B : Blocks Ω F J b) (d : Fin J → Fin b → Attempt Ω A)
    (U : Set Ω) (C q : ℝ), 0 < C → 0 < q →
    Measurable (mass w) → Integrable (mass w) P →
    AttemptFamily P ν ρ w B d U C q →
    (∀ j k, P ((d j k).guardTest ρ q)ᶜ ≤
      (1 + ENNReal.ofReal (C / q)) * P (d j k).guardᶜ) ∧
    BlockLaws P ν w B U (C / q)

end TetrominoDeposition.Ordered
