/-
Le Chen. Finite determinants for P:tt-exchange, Book, Chapter 16.
-/
module

public import TetrominoDeposition.Ordered.FrequencyTarget

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {O X F A : Type*} [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace F] [MeasurableSpace A] {τ : Measure O} {Q : Measure X}
  {ν : Measure F} {ρ : Measure A} {m b : ℕ} {ε η M q C θ c S D R : ℝ}

/-- Two cuts first, then the two independent clock copies. -/
abbrev Joint (O X : Type*) := (O × O) × (X × X)

def rearrange (z : Joint O X) : (O × X) × (O × X) :=
  ((z.1.1, z.2.1), (z.1.2, z.2.2))

abbrev jointLaw (τ : Measure O) (Q : Measure X) :=
  (τ.prod τ).prod (Q.prod Q)

/-- The two weights on the bulk with truncation, an exceptional set,
and the two full integrals. -/
structure Experiment (Ω : Type*) where
  x : Ω → ℝ
  y : Ω → ℝ
  bad : Set Ω
  fullX : ℝ
  fullY : ℝ

namespace Experiment

variable {Ω : Type*} [MeasurableSpace Ω]

def sum (e : Experiment Ω) (z : Ω) := e.x z + e.y z

def bulkX (e : Experiment Ω) (P : Measure Ω) (c : ℝ) := c * ∫ z, e.x z ∂P
def bulkY (e : Experiment Ω) (P : Measure Ω) (c : ℝ) := c * ∫ z, e.y z ∂P

/-- c is the total cut mass of the bulk. D charges the discarded mass,
R the full-to-bulk loss, M the pointwise envelope and S the total mass. -/
structure Bounds (e : Experiment Ω) (P : Measure Ω) (c M S D R : ℝ) : Prop where
  x_meas : Measurable e.x
  y_meas : Measurable e.y
  bad_meas : MeasurableSet e.bad
  x_int : Integrable e.x P
  y_int : Integrable e.y P
  range : ∀ᵐ z ∂P, 0 ≤ e.x z ∧ 0 ≤ e.y z ∧ e.sum z ≤ M
  exception : c * (∫ z in e.bad, e.sum z ∂P) ≤ D
  x_loss : e.bulkX P c ≤ e.fullX
  y_loss : e.bulkY P c ≤ e.fullY
  loss : e.fullX - e.bulkX P c + (e.fullY - e.bulkY P c) ≤ R
  total : e.fullX + e.fullY ≤ S

end Experiment

def paired (l r : Experiment (O × X)) : Weights (Joint O X) := fun z i =>
  if i then (r.x (rearrange z).2, r.y (rearrange z).2)
  else (l.x (rearrange z).1, l.y (rearrange z).1)

/-- Inputs on the original radius list, before taking blocks, deleting
any frequency exceptions, or constructing weighted changes. -/
structure RadiusLaws (P : Measure (Joint O X)) (ν : Measure F) (ρ : Measure A)
    (w : Weights (Joint O X)) (T : Tests (Joint O X) m) (b : ℕ) (C q : ℝ)
    (r : Fin m → Radius (Joint O X) F) (d : Fin m → Attempt (Joint O X) A) : Prop where
  fixed : ∀ i, FixedLaws P ν w (r i)
  local_laws : ∀ i, AttemptLaws P ν ρ w T.V C q (r i) (d i)
  candidates : ∀ x ∈ T.V, ∀ i, T.ok i x → x ∈ (d i).candidate ρ q (r i)
  nested : ∀ i j : Fin m, i.val + b ≤ j.val → Nested (r i) (r j)
  earlier : ∀ j, ∀ᵐ z ∂P.prod ρ, z.1 ∈ (d j).guard → (d j).output z ∈ (d j).guard →
    ∀ i : Fin m, i.val + b ≤ j.val →
    let y := (d j).output z
    (∀ f, (r i).fill z.1 f = (r i).fill y f) ∧
    (z.1 ∈ (r i).shell ↔ y ∈ (r i).shell) ∧
    (z.1 ∈ (d i).exterior ν ρ q (r i) ↔ y ∈ (d i).exterior ν ρ q (r i))

def exceptionalCost (m : ℕ) (ε η c M S D : ℝ) :=
  2*D*S + c^2 * M^2 * (η + 4 * (2*ε)^m)

def bulkError (J : ℕ) (θ S Z : ℝ) :=
  Z + Real.exp (-((1 - θ⁻¹)/4) * J) * (2 * S^2 + θ^J * Z)

/-- Conditional paired determinant bounds at a finite scale, before
choosing the asymptotic parameters. No list or exchange estimate assumed. -/
def ConditionalDeterminant.{u,v,s,t} : Prop :=
  ∀ (O : Type u) (X : Type v) (F : Type s) (A : Type t)
    [MeasurableSpace O] [MeasurableSpace X] [MeasurableSpace F] [MeasurableSpace A]
    (τ : Measure O) (Q : Measure X) (ν : Measure F) (ρ : Measure A)
    [IsProbabilityMeasure τ] [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    (m b : ℕ) (ε η c M S D R C q θ : ℝ)
    (l r : Experiment (O × X)) (T : Tests (Joint O X) m)
    (rad : Fin m → Radius (Joint O X) F) (d : Fin m → Attempt (Joint O X) A),
    0 < b → 10*b ≤ m → 0 ≤ ε → ε ≤ 1 → 0 ≤ c → 0 ≤ M → 0 ≤ S → 0 ≤ D →
    0 < C → 0 < q → 1 < θ → (θ - 1) * (C/q) ≤ 1/2 →
    l.Bounds (τ.prod Q) c M S D R → r.Bounds (τ.prod Q) c M S D R →
    (∀ z, (rearrange z).1 ∉ l.bad → (rearrange z).2 ∉ r.bad →
      0 < mass (paired l r) z → z ∈ T.V) →
    FrequencyLaws (τ.prod τ) (Q.prod Q) T ε η →
    RadiusLaws (jointLaw τ Q) ν ρ (paired l r) T b C q rad d →
    let P := τ.prod Q
    let B := bulkError (m / (2*b)) θ S (exceptionalCost m ε η c M S D)
    |l.bulkX P c * r.bulkY P c - l.bulkY P c * r.bulkX P c| ≤ B ∧
    |l.fullX * r.fullY - l.fullY * r.fullX| ≤ B + 2 * R * S

end TetrominoDeposition.Ordered
