/-
Le Chen. Conditional weighted selection in P:tt-exchange. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Ordered.Target
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] {J b : ℕ}

/-- The candidate radii and the event T at each candidate. Columns range
over the first b entries in each complete block of 2b dyadic radii. -/
structure Blocks (Ω F : Type*) (J b : ℕ) where
  atRadius : Fin J → Fin b → Radius Ω F
  trial : Fin J → Fin b → Set Ω

def Blocks.select (B : Blocks Ω F J b) (pick : Fin J → Fin b) : List (Radius Ω F) :=
  List.ofFn fun j => B.atRadius j (pick j)

def Blocks.miss (B : Blocks Ω F J b) (j : Fin J) (k : Fin b) (x : Ω) : ℝ :=
  if x ∈ B.trial j k then 0 else 1

/-- Weighted law at deterministic cuts, or for the joint experiment with
normalized cut measure. -/
def weighted (P : Measure Ω) (w : Weights Ω) : Measure Ω :=
  P.withDensity fun x => ENNReal.ofReal (mass w x)

/-- Successful input/output pairs for one radius. Use the restricted success
law weighted by Λ and scaled by 2/p. K may be taken equal to 2 C_* / p.
The output need not be in U. No first-success requirement occurs here. -/
structure Change (m : Measure Ω) (ν : Measure F) (B : Blocks Ω F J b)
    (U : Set Ω) (K : ℝ) (j : Fin J) (k : Fin b) (π : Measure (Ω × Ω)) : Prop where
  finite : IsFiniteMeasure π
  lower : m.restrict (U ∩ B.trial j k) ≤ π.map Prod.fst
  upper : π.map Prod.snd ≤ ENNReal.ofReal K • m
  success : ∀ᵐ z ∂π, z.2 ∈ good ν (B.atRadius j k)
  earlier : ∀ᵐ z ∂π, ∀ i : Fin J, i < j → ∀ a : Fin b,
    (z.1 ∈ good ν (B.atRadius i a) ↔ z.2 ∈ good ν (B.atRadius i a)) ∧
    (z.1 ∈ B.trial i a ↔ z.2 ∈ B.trial i a)

structure BlockLaws (P : Measure Ω) (ν : Measure F) (w : Weights Ω)
    (B : Blocks Ω F J b) (U : Set Ω) (K : ℝ) : Prop where
  fixed : ∀ j k, FixedLaws P ν w (B.atRadius j k)
  nested : ∀ i j, i < j → ∀ a k, Nested (B.atRadius i a) (B.atRadius j k)
  trial_meas : ∀ j k, MeasurableSet (B.trial j k)
  typical : MeasurableSet U
  frequent : ∀ x ∈ U, 4 * (∑ j, ∑ k, B.miss j k x) ≤ (J : ℝ) * b
  changes : ∀ j k, ∃ π, Change (weighted P w) ν B U K j k π

/-- Conditional finite selection. One list works for both the failure mass
and the signed integral. The exponent is a numerical choice for the proof. -/
def ConditionalSelection.{u,v} : Prop :=
  ∀ (Ω : Type u) (F : Type v) [MeasurableSpace Ω] [MeasurableSpace F]
    (P : Measure Ω) (ν : Measure F) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (w : Weights Ω) (J b : ℕ) (B : Blocks Ω F J b) (U : Set Ω) (K θ : ℝ),
    0 < J → 0 < b → 0 < K → 1 < θ → (θ - 1) * K ≤ 1 / 2 →
    (∀ᵐ ω ∂P, ∀ k, 0 ≤ (w ω k).1 ∧ 0 ≤ (w ω k).2) →
    Integrable (signed w) P → Integrable (mass w) P →
    BlockLaws P ν w B U K →
    let m := weighted P w
    let δ := (1 - θ⁻¹) / 4
    ∃ pick : Fin J → Fin b,
      let rs := B.select pick
      |∫ ω, signed w ω ∂P| ≤ m.real (stopped ν rs)ᶜ ∧
      m.real (stopped ν rs)ᶜ ≤ m.real Uᶜ + Real.exp (-δ * J) *
        (2 * m.real univ + θ ^ J * m.real Uᶜ)

end TetrominoDeposition.Ordered
