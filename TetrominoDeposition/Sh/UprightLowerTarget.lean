/-
Le Chen. T:sh-order, I6. Ties and the lower variance bound for the upright bar, L:sh-i6.
Book, Chapter 20, proof. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightContactMomentsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical

universe u

variable {Ω : Type*}

/-- X_n = F_t(0) - F_t(n) from flat data. -/
def diff (N : Ω → Counts) (t : Time) (n : ℕ) (ω : Ω) : ℝ :=
  field N t 0 0 ω - field N t 0 n ω

/-- Flat optimizers from the outputs 0 and n can meet by backward age t/2. At age t/2 they are at a
common site z, and from there they take the same word to the free end x. -/
def Meet (N : Ω → Counts) (t : Time) (n : ℕ) (ω : Ω) : Prop :=
  let r := t / 2
  ∃ (z x : ℤ) (past left right : List ℤ) (v l b : ℝ),
    moves (3/4) (N ω) full 0 z (Ioc 0 r) past x v ∧
    moves (3/4) (N ω) full r 0 (Ioc r t) left z l ∧
    moves (3/4) (N ω) full r n (Ioc r t) right z b ∧
    v + l = field N t 0 0 ω ∧ v + b = field N t 0 n ω

variable [MeasurableSpace Ω]

/-- U_n(a/4) = E(X_n - a/4)₊. -/
def hinge (P : Measure Ω) (N : Ω → Counts) (t : Time) (n : ℕ) (a : ℤ) : ℝ :=
  ∫ ω, max (diff N t n ω - (a : ℝ) / 4) 0 ∂P

/-- U_{n+1}(a/4) - U_n(a/4). -/
def gain (P : Measure Ω) (N : Ω → Counts) (t : Time) (n : ℕ) (a : ℤ) : ℝ :=
  hinge P N t (n + 1) a - hinge P N t n a

/-- A_n = E X_n² / 2. -/
def half (P : Measure Ω) (N : Ω → Counts) (t : Time) (n : ℕ) : ℝ :=
  (∫ ω, diff N t n ω ^ 2 ∂P) / 2

/-- X_n is centred, square integrable and in the quarter lattice. The gains are nonnegative and a
quarter of their sum over all lattice prices is A_{n+1} - A_n. -/
def Identity : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n →
      let X := diff N t n
      let D := gain P N t n
      MemLp X 2 P ∧ (∫ ω, X ω ∂P) = 0 ∧ (∀ᵐ ω ∂P, ∃ a : ℤ, X ω = (a : ℝ) / 4) ∧
      (∀ a, 0 ≤ D a) ∧ HasSum (fun a => D a / 4) (half P N t (n + 1) - half P N t n)

/-- The inequality for a set S of lattice prices. The constant depends on ε only. -/
def PriceLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n → ∀ S : Set ℤ,
        let E := {ω | Meet N t n ω ∧ ∃ a ∈ S, diff N t n ω = (a : ℝ) / 4}
        let D := gain P N t n
        NullMeasurableSet E P ∧ Summable (fun a : S => D a) ∧
          c * (P.real E - ε) ≤ ∑' a : S, D a

/-- The increment of A_n, the lower bound for L_t and the lower bound for the variance of the
physical height, for all large t. -/
def VarianceLower : Prop :=
  ∃ (c : ℝ) (t₀ : Time), 0 < c ∧ 2 ≤ t₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ t →
        let L := Growth.mad P N t 0
        let A := half P N t
        (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ c * t / (1 + L) ^ 2 → c ≤ A (n + 1) - A n) ∧
        c * (t : ℝ) ^ (1 / 4 : ℝ) ≤ L ∧
        MemLp (height N t) 2 P ∧ c * √(t : ℝ) ≤ variance (height N t) P

end TetrominoDeposition.Sh.Upright.Ties

namespace TetrominoDeposition.Sh

/-- The conclusion of L:sh-i6. -/
def UprightLower.{u} : Prop :=
  Upright.Ties.Identity.{u} ∧ Upright.Ties.PriceLower.{u} ∧ Upright.Ties.VarianceLower.{u}

/-- **I6, L:sh-i6**, from I1, I2, I3, I4 and I5. -/
def UprightLowerFromContacts.{u} : Prop :=
  UprightGrowth.{u} → UprightStationary.{u} → UprightMeanPower.{u} → Upright.Tilts.NearZero.{u} →
    UprightEnvelope.{u} → UprightSecants.{u} → UprightContactMoments.{u} → UprightLower.{u}

end TetrominoDeposition.Sh
