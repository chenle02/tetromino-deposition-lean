/-
Le Chen. T:sh-order, X4b. Integrated error from truncating the two cut weights. Book,
Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.VacancyWindowsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh

open Graphical Anchor Exchange

universe u

namespace Vacancy

/-- E:sh-vacancy-4 for the ordinary flat anchor gradient, including age zero. -/
def BondTail (η : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, ∀ x : ℝ, 1 ≤ x →
        P.real {ω | x < |xi 1 (N ω) t 0 1 - xi 1 (N ω) t 0 0|} ≤
          C * Real.exp (-(c * x^η))

/-- Joint readers and the bound for Exchange.Sample.Regular, before
the spatial cutoff. The reader uses a dummy price as for X and Y. -/
def CapReaders : Prop :=
  ∀ T : Time, 0 < T → ∀ A B : Sources, Separated A B → ∀ L : ℝ,
    (∀ z : ℤ, Version T (fun n s _ => capped n T A B (s,z) L)) ∧
    (0 < L → ∀ n : Counts, good n → ∀ o : Cut, o.1 ∈ Ioo 0 (T : ℝ) →
      Integrable (density n T A B o L) ∧
      capped n T A B o L ∈ Icc 0 (min (X n T A B o) (4 * L^2)))

def inside (n : ℕ) (o : Cut) : Prop := |o.2| ≤ (n : ℤ)^4

def keptX (n : ℕ) (L : ℝ) (w : Counts) (T : Time) (A B : Sources) (o : Cut) : ℝ :=
  if inside n o then capped w T A B o L else 0

def keptY (n : ℕ) (w : Counts) (T : Time) (A B : Sources) (o : Cut) : ℝ :=
  if inside n o then Y w T A B o else 0

/-- Integrate the absolute losses before any cancellation between sites,
between the two weights or between clock samples. -/
def loss (n : ℕ) (L : ℝ) (w : Counts) (T : Time) (A B : Sources) (o : Cut) : ℝ :=
  |X w T A B o - keptX n L w T A B o| + |Y w T A B o - keptY n w T A B o|

def inRange (n : ℕ) (A : Sources) : Prop :=
  ∀ i, |A.site i| ≤ (n : ℤ)^2

/-- One power a suffices for every requested decay M. The threshold
and constant are uniform in the space, horizon, sites and real offers. -/
def Truncation (a : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ L : ℝ, (Real.log (n : ℝ))^a ≤ L →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ T : Time, (n : ℝ) ≤ T → (T : ℝ) ≤ (n : ℝ)^2 →
      ∀ A B : Sources, Separated A B → inRange n A → inRange n B →
        Integrable (fun q => loss n L (N q.2) T A B q.1) ((cuts 1 T).prod P) ∧
        (∫ o, ∫ ω, loss n L (N ω) T A B o ∂P ∂cuts 1 T) ≤ C * (n : ℝ)^(-M)

end Vacancy

open Vacancy

def AnchorVacancyTruncation : Prop :=
  CapReaders ∧ BondTail.{u} 1 ∧
    ∀ η : ℝ, 0 < η → BondTail.{u} η → ∀ a : ℝ, 1 < a*η → Truncation.{u} a

end TetrominoDeposition.Sh
