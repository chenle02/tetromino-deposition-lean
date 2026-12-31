/-
Le Chen. Stopped retention for finite trials and independent fields. For Chapter 13.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.Retention

/-- One fair keep bit and an independent extra bit of parameter δ.
A rule sees the past outputs in reverse chronological order. -/
abbrev Trial := Bool × Bool
abbrev Rule := List Bool → Bool

structure State where
  past : List Bool
  density : ℝ
  eligible : ℕ

def initial : State := ⟨[],1,0⟩

def active (e : Rule) (x : State) : Bool :=
  e x.past && decide (x.density < 2)

/-- Count ordinary eligibility even after stopping. Update the density
on an active trial, including the one reaching the threshold. -/
def advance (δ : ℝ) (e : Rule) (x : State) (b : Bool) : State :=
  ⟨b :: x.past,
    if active e x then x.density * (if b then 1+δ else 1-δ) else x.density,
    x.eligible + (if e x.past then 1 else 0)⟩

/-- False gives the ordinary experiment. True also retains an active
point whose second bit is true. -/
def run (δ : ℝ) (extra : Bool) : List Rule → State → List Trial → State
  | e::es, x, b::bs =>
    run δ extra es (advance δ e x (b.1 || (extra && active e x && b.2))) bs
  | _, x, _ => x

/-- Average over independent trials. The length is the number of rules. -/
def average (δ : ℝ) : ℕ → (List Trial → ℝ) → ℝ
  | 0, F => F []
  | n+1, F =>
    let m := fun a b => average δ n (fun l => F ((a,b)::l))
    ((1-δ) * (m false false + m true false) + δ * (m false true + m true true)) / 2

/-- The deterministic inclusion before a stop. At every trial keep
all ordinary points. When the final density is below two, keep every
eligible extra as well. -/
def respects (always : Prop) : List Rule → List Bool → List Trial → List Bool → Prop
  | [], _, [], [] => True
  | e::es, p, b::bs, a::ys =>
    (b.1 = true → a = true) ∧
    (always → e p = true → b.2 = true → a = true) ∧
    respects always es (a::p) bs ys
  | _, _, _, _ => False

/-- Exact change of law of the final state for any real test, with
a bound in terms of the ordinary expected number of eligible trials. -/
def StoppedTrials : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ L : List Rule,
    let O := run δ false L initial
    let A := run δ true L initial
    let E := average δ L.length
    let C := E (fun l => ((O l).eligible : ℝ))
    (∀ l : List Trial, l.length = L.length →
      0 ≤ (O l).density ∧ (O l).density ≤ 4 ∧
      0 ≤ (A l).density ∧ (A l).density ≤ 4 ∧
      (O l).past.reverse = l.map Prod.fst ∧
      respects ((A l).density < 2) L [] l (A l).past.reverse) ∧
    (∀ F : State → ℝ, E (fun l => F (A l)) = E (fun l => (O l).density * F (O l))) ∧
    E (fun l => (O l).density) = 1 ∧
    E (fun l => ((O l).density - 1)^2) ≤ 4 * δ^2 * C ∧
    E (fun l => if 2 ≤ (A l).density then 1 else 0) ≤ 16 * δ^2 * C

abbrev Slot := ℤ × ℕ
abbrev TrialField := Slot → Trial

def trialLaw (δ : unitInterval) : Measure Trial :=
  (bernoulliMeasure true false unitInterval.half).prod (bernoulliMeasure true false δ)

instance (δ : unitInterval) : IsProbabilityMeasure (trialLaw δ) := by
  unfold trialLaw
  infer_instance

def fieldLaw (δ : unitInterval) : Measure TrialField :=
  Measure.infinitePi fun _ => trialLaw δ

/-- Replace the entries of the given field at the listed slots, in order. -/
def fill : List Slot → TrialField → List Trial → TrialField
  | j::js, x, b::l => fill js (update x j b) l
  | _, x, _ => x

def resample (δ : unitInterval) (J : List Slot) (f : TrialField → ℝ) (x : TrialField) :=
  average δ J.length (fun l => f (fill J x l))

/-- For each fixed exterior there is a finite trial calculation
using only the earlier outputs. Tests Y and Z give the same
nonnegative observable before and after the change of law.
The two other quantities record eligibility and stopping. -/
def Represents (δ : unitInterval) (J : List Slot) (Y Z C S : TrialField → ℝ) : Prop :=
  ∀ x : TrialField, ∃ (L : List Rule) (F : State → ℝ), L.length = J.length ∧
    ∀ l : List Trial, l.length = L.length →
    let a := run δ true L initial l
    let o := run δ false L initial l
    let y := fill J x l
    0 ≤ F o ∧ Y y = F o ∧ Z y = F a ∧ C y = o.eligible ∧
      S y = if 2 ≤ a.density then 1 else 0

/-- Unchanged mean after resampling. Conditional bounds for the stopped
change of retention probabilities given integrability and Represents. -/
def FieldBounds : Prop :=
  ∀ (δ : unitInterval) (J : List Slot),
    let P := fieldLaw δ
    IsProbabilityMeasure P ∧
    (∀ f : TrialField → ℝ, Integrable f P →
      Integrable (resample δ J f) P ∧ (∫ x, resample δ J f x ∂P) = ∫ x, f x ∂P) ∧
    ∀ Y Z C S : TrialField → ℝ, Integrable Y P → Integrable Z P → Integrable C P →
      Integrable S P → Represents δ J Y Z C S →
      (∫ x, Z x ∂P) ≤ 4 * (∫ x, Y x ∂P) ∧
      (∫ x, S x ∂P) ≤ 16 * (δ:ℝ)^2 * (∫ x, C x ∂P)

/-- Exact finite law and resampling, with conditional bounds on the
field given integrability and the representation by earlier decisions. -/
def RetentionComparison : Prop := StoppedTrials ∧ FieldBounds

end TetrominoDeposition.Cell.Retention
