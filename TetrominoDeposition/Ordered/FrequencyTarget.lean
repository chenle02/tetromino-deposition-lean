/-
Le Chen. Input frequency in P:tt-exchange, Book, Chapter 16.
-/
module

public import TetrominoDeposition.Ordered.ChangeTarget
public import Mathlib.Probability.Independence.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω O X : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X]
  {m : ℕ} {τ : Measure O} {Q : Measure X} {ε η : ℝ}

/-- Number of failures among all m dyadic radii at one configuration. -/
def failures (E : Fin m → Set Ω) (x : Ω) : ℕ :=
  ∑ i, if x ∈ E i then 1 else 0

def excess (E : Fin m → Set Ω) : Set Ω :=
  {x | m < 100 * failures E x}

/-- Input tests at a fixed pair of cuts. Mask the other parity by the
empty event. Joint independence of the two parity classes is unnecessary. -/
def LocalTest (Q : Measure X) (ε : ℝ) (E : Fin m → Set X) : Prop :=
  (∀ i, Q.real (E i) ≤ ε ^ 200) ∧
  ∀ c : Fin 2, iIndepSet (fun i : Fin m => if i.val % 2 = c.val then E i else ∅) Q

def CutTest (τ : Measure O) (Q : Measure X) (ε : ℝ)
    (E : Fin m → Set (O × X)) : Prop :=
  (∀ i, MeasurableSet (E i)) ∧ ∀ᵐ o ∂τ, LocalTest Q ε (fun i => Prod.mk o ⁻¹' E i)

/-- Failure events. V already excludes exceptional cuts, clocks and zero
weight. The left and right meeting exceptions can depend on both cuts. -/
structure Tests (Ω : Type*) (m : ℕ) where
  V : Set Ω
  shell : Fin m → Set Ω
  extra : Fin m → Set Ω
  guard : Fin m → Set Ω
  left : Fin m → Set Ω
  right : Fin m → Set Ω

def Tests.ok (T : Tests Ω m) (i : Fin m) (x : Ω) : Prop :=
  x ∉ T.shell i ∧ x ∉ T.extra i ∧ x ∉ T.guard i ∧ x ∉ T.left i ∧ x ∉ T.right i

structure FrequencyLaws (τ : Measure O) (Q : Measure X) (T : Tests (O × X) m)
    (ε η : ℝ) : Prop where
  regular : MeasurableSet T.V
  shell_meas : ∀ i, MeasurableSet (T.shell i)
  shell_tail : (τ.prod Q).real (excess T.shell) ≤ η
  extra : CutTest τ Q ε T.extra
  guard : CutTest τ Q ε T.guard
  left : ∀ x ∈ T.V, 50 * failures T.left x ≤ m
  right : ∀ x ∈ T.V, 50 * failures T.right x ≤ m

/-- The finite input budget for the first b indices of each full 2b block.
The conclusion supplies a single U on the joint experiment. -/
def ConditionalFrequency.{u,v,s,t} : Prop :=
  ∀ (m b : ℕ), 0 < b → 10 * b ≤ m →
    let J := m / (2*b)
    0 < J ∧ ∃ idx : Fin J → Fin b → Fin m,
      (∀ j k, (idx j k).val = 2*b*j.val + k.val) ∧
      (∀ i j, i < j → ∀ a k, (idx i a).val + b ≤ (idx j k).val) ∧
      ∀ (O : Type u) (X : Type v) (F : Type s) (A : Type t)
        [MeasurableSpace O] [MeasurableSpace X] [MeasurableSpace A]
        (τ : Measure O) (Q : Measure X) (ρ : Measure A)
        [IsProbabilityMeasure τ] [IsProbabilityMeasure Q]
        (T : Tests (O × X) m) (ε η M q : ℝ)
        (w : Weights (O × X)) (B : Blocks (O × X) F J b)
        (d : Fin J → Fin b → Attempt (O × X) A),
        0 ≤ ε → ε ≤ 1 → 0 ≤ M → FrequencyLaws τ Q T ε η →
        (∀ᵐ x ∂τ.prod Q, ∀ k, 0 ≤ (w x k).1 ∧ 0 ≤ (w x k).2) →
        Integrable (mass w) (τ.prod Q) → (∀ᵐ x ∂τ.prod Q, mass w x ≤ M) →
        (∀ x ∈ T.V, ∀ j k, T.ok (idx j k) x →
          x ∈ (d j k).candidate ρ q (B.atRadius j k)) →
        ∃ U : Set (O × X), MeasurableSet U ∧ U ⊆ T.V ∧
          (weighted (τ.prod Q) w).real Uᶜ ≤
            (weighted (τ.prod Q) w).real T.Vᶜ + M * (η + 4 * (2 * ε)^m) ∧
          ∀ x ∈ U, 4 * (∑ j, ∑ k,
            if x ∈ (d j k).candidate ρ q (B.atRadius j k) then (0 : ℝ) else 1) ≤ (J : ℝ) * b

end TetrominoDeposition.Ordered
