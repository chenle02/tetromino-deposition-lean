/-
Le Chen. The fresh interval and the two far ends in L:tt-double. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleRestrictionTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical

namespace Triple

/-- The input walk and the full gain at zero at a given age. -/
abbrev AgeSample := Profile ℝ × ℝ

def ageCov (κ : ℕ → Measure AgeSample) (m r : ℕ) : ℝ :=
  covariance (fun w : AgeSample => w.2)
    (fun w => (w.1 r - w.1 (-(r : ℤ))) ^ 2) (κ m)

/-- The same age-n law on the first and fresh intervals. The age-2n gain
is paired with the original walk. All three identities are joint laws. -/
def Ages (M : ℕ → Measure MiddleSample) (F : ℕ → Measure FreshSample)
    (κ : ℕ → Measure AgeSample) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (M n).map (fun s => (s.2.1, s.2.2.1 0)) = κ n ∧
    (M n).map (fun s => (s.2.1, s.2.2.2)) = κ (2 * n) ∧
    (F n).map (fun s => (s.2.1, s.2.2)) = κ n

/-- Four entire-path cuts at radius ⌊r/8⌋ about their respective outputs.
Only the second gain at zero has age 2n. -/
inductive CutGain
  | zero | two | plus | minus

/-- The raw middle observations, inner walk increment and four losses
(full gain minus the corresponding gain with its entire path restricted). -/
abbrev FarSample := (Middle → ℝ) × ℝ × (CutGain → ℝ)

def readEnds (r : ℕ) (s : MiddleSample) : (Middle → ℝ) × ℝ :=
  (readMiddle r s, s.2.1 (r / 2 : ℕ) - s.2.1 (-((r / 2 : ℕ) : ℤ)))

def Cuts (r : ℕ → ℕ) (M : ℕ → Measure MiddleSample) (Λ : ℕ → Measure FarSample) : Prop :=
  (∀ᶠ n : ℕ in atTop, (Λ n).map (fun s => (s.1, s.2.1)) = (M n).map (readEnds (r n))) ∧
  ∀ L : ℝ, 0 < L → ∀ i : CutGain,
    AtScale (fun n => (Λ n).map (fun s => s.2.2)) i (fun n => (n : ℝ) ^ (-L))

def cutG (s : FarSample) : ℝ :=
  (s.1 .gainTwo - s.2.2 .two) - (s.1 .gainZero - s.2.2 .zero)

def cutJ (s : FarSample) : ℝ :=
  (s.1 .gainPlus - s.2.2 .plus) - (s.1 .gainMinus - s.2.2 .minus)

def outer (s : FarSample) : ℝ :=
  s.1 .walkPlus - s.1 .walkMinus - s.2.1

/-- Each independence concerns a pair and one other variable. -/
def Separated (Λ : ℕ → Measure FarSample) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    IndepFun (fun s : FarSample => (outer s, cutJ s)) cutG (Λ n) ∧
    IndepFun (fun s : FarSample => (s.2.1, cutG s)) cutJ (Λ n) ∧
    (∫ s, cutJ s ∂Λ n) = 0

end Triple

/-- Conditional fresh identity and E:tt-far with the gain difference
expanded against one age law. Both ages use the same radius r(n). -/
def TripleFar : Prop :=
  ∀ (b : ℕ → ℝ) (ε : ℝ) (D : ℝ≥0), 0 < ε → Doubling.Scale b →
    (∀ᶠ n : ℕ in atTop, b n ≤ (n : ℝ)) →
    ∀ (ν : Gaussian.Law) [IsProbabilityMeasure ν]
      (M : ℕ → Measure Triple.MiddleSample) [∀ n, IsProbabilityMeasure (M n)]
      (F : ℕ → Measure Triple.FreshSample) [∀ n, IsProbabilityMeasure (F n)]
      (κ : ℕ → Measure Triple.AgeSample) [∀ m, IsProbabilityMeasure (κ m)]
      (Λ : ℕ → Measure Triple.FarSample) [∀ n, IsProbabilityMeasure (Λ n)],
    let r := Doubling.radius b ε
    let ω := fun n => (M n).map (Triple.readMiddle (r n))
    let ω' := fun n => (F n).map (Triple.readFresh (r n))
    let U := fun n => Triple.middleCov (r n) (M n)
    let V := fun n => Triple.freshCov (r n) (F n)
    let K := Triple.ageCov κ
    Gaussian.Walk ν D → (∀ᶠ n : ℕ in atTop, (M n).map (fun s => s.2.1) = ν) →
    Triple.Ages M F κ → Triple.Gains ω ω' b → Triple.Endpoints ω ω' r →
    Triple.Cuts r M Λ → Triple.Separated Λ →
    Doubling.Fresh K r V ∧ Doubling.Far K r U

end TetrominoDeposition.Endgame
