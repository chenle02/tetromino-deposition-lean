/-
Le Chen. D1–D3, inputs for AnchorCrossings. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossingsTarget
public import TetrominoDeposition.Shells.Interior.SlabCost

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Crossing.Parts

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales kappa)
open Shells.Diameter (Region)
open Shells.Lines (Clock Change Coupled Adds)
open Refill (cost)

universe u

/-- The same two-sided law and speed as in the conclusion. -/
def ForLaw (F : (ℝ → ℝ) → Scales → Measure AxisZ → Prop) : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
    let Q := P.map (fun ω => Cell.storeField (Cell.fieldOf (N ω) full))
    F g S (Q.prod Q)

/-- The common truncated dual. Only positive durations are compared. -/
def Continuation (g : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (q : ℝ) : Prop :=
  0 < q ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ h x : ℝ, 0 < h →
    IsLUB ((fun p => p*x - h*kappa g p) '' Icc (-lam) lam) (Φ h x) ∧
    (|x| ≤ q*h → IsLUB (range fun p => p*x - h*kappa g p) (Φ h x))

/-- A1, first display only. The polynomial estimate may use a smaller cone. -/
def DualBounds : Prop := ForLaw.{u} fun g S _ =>
  ∀ Φ q, Continuation g Φ q →
    (∀ h x, 0 < h → 0 ≤ Φ h x) ∧
    (∀ h t x, 0 < h → h ≤ t → Φ t x ≤ Φ h x) ∧
    ∃ (C q' : ℝ) (m : ℕ), 1 ≤ C ∧ q' ∈ Ioc 0 q ∧ 1 ≤ m ∧
      ∀ᶠ t : ℝ in atTop, ∀ x,
        (S.W t ≤ |x| → S.B t * (|x| / S.W t) / C ≤ Φ t x) ∧
        (|x| ≤ q'*t → Φ t x ≤ C * S.B t * (1 + |x| / S.W t)^m)

/-- III.3 at relative error 1/8. The reward in both inequalities counts moves. -/
def Comparison (S : Scales) (v : ℝ) (Φ : ℝ → ℝ → ℝ) (q C : ℝ) (k : ℕ)
    (a T y u : ℝ) (X : AxisZ) : Prop :=
  ∀ c d, IsLayer none c → IsLayer none d →
    a ≤ time c → time d ≤ a+T → time c < time d → ∀ i j : ℤ,
    let h := time d - time c
    let x := (j:ℝ) - i
    let A := Interior.allowance S T y u h i j
    (∀ p, Endpoints X none c d i j p →
      (1-1/8) * Φ h x - C * S.errB h * A^k ≤ cost v p) ∧
    (|x| ≤ q*h → C * A^k ≤ h → ∃ p, Endpoints X none c d i j p ∧
      cost v p ≤ (1+1/8) * Φ h x + C * S.errB h * A^k)

def Slabs : Prop := ForLaw.{u} fun g S μ =>
  ∃ (Φ : ℝ → ℝ → ℝ) (q C : ℝ) (k : ℕ), Continuation g Φ q ∧ 1 ≤ C ∧ 1 ≤ k ∧
    ∀ T : ℝ, S.t₀ ≤ T → ∀ a : ℝ, ∀ y : ℤ, ∀ u : ℝ, 1 ≤ u →
      ∃ E : Set AxisZ, MeasurableSet E ∧ (Region.mk a (a+T) univ).Local (fun X => X ∈ E) ∧
        μ.real Eᶜ ≤ C * Real.exp (-u) ∧
        ∀ X, RegularAxis X → (∀ z, ¬ Launch X a z ∧ ¬ Launch X (a+T) z) → X ∈ E →
          Comparison S (g 0) Φ q C k a T y u X

/-- IV.1(1), restricted to a single centre and unit saving. -/
def ConfinedReturn : Prop := ForLaw.{u} fun g S μ =>
  ∃ D p t₁ : ℝ, 1 ≤ D ∧ 0 < p ∧ S.t₀ ≤ t₁ ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ a : ℝ, ∀ z : ℤ,
      let R := Region.mk a (a+t) (siteWindow z (D*S.W t))
      ∃ E : Set AxisZ, Reads (fun X => ∃ h : History,
        Endpoints X none (before a) (before (a+t)) z z h ∧
          h.Confined none R.sites ∧ cost (g 0) h ≤ -S.B t) E ∧
        R.Local (fun X => X ∈ E) ∧ R.Increasing E ∧ p ≤ μ.real E

/-- A3, one finite box. Only the upper density and almost sure success
of conditioning are needed. The action uses a common seed on the core. -/
def Condition : Prop := ForLaw.{u} fun _ _ μ =>
  ∃ (V : Type) (_ : MeasurableSpace V) (ν : Measure V) (_ : IsProbabilityMeasure ν),
    ∀ R : Region, R.lo < R.hi → R.sites.Finite → ∀ E : Set AxisZ,
      MeasurableSet E → R.Local (fun X => X ∈ E) → R.Increasing E → 0 < μ E →
      ∃ (U : Clock → V → Points) (f : Clock → V → Clock),
        Change R U f ∧ (∀ X x u, u ∈ U X x → u.2.2 = true) ∧
        ∀ Q : Region, Q.lo ≤ R.lo → R.hi ≤ Q.hi → R.sites ⊆ Q.sites →
        ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 4 →
        ∀ (Θ : Measure (ι → Clock)) [IsProbabilityMeasure Θ], Coupled Θ μ Q →
          (∀ᵐ w ∂Θ.prod ν, ∀ i, Adds (U (w.1 i) w.2) (w.1 i) (f (w.1 i) w.2) ∧
            (f (w.1 i) w.2).1 ∈ E) ∧
          (Θ.prod ν).map (fun w i => f (w.1 i) w.2) ≤ (μ E)⁻¹ • Θ

/-- Each premise has its own supplier obligation. No part of PanelsAt
or Prescribed is a hypothesis. -/
def FromInputs : Prop :=
  DualBounds.{u} → Slabs.{u} → ConfinedReturn.{u} → Condition.{u} → AnchorCrossings.{u}

end TetrominoDeposition.Sh.Crossing.Parts
